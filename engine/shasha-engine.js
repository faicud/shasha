/*
 * محرك شاشة داخل المتصفح (Web Worker)
 *
 * يقرأ ملف الفيديو من السيرفر على دفعات (HTTP Range)، ويفتحه بمكتبة FFmpeg (libav.js / WebAssembly)،
 * وينسخ الصورة كما هي، والصوت: ينسخه لو الجهاز يشغّله، وإلا يحوّله لـ AAC.
 * الناتج MP4 مجزّأ يشغّله المشغّل عن طريق MediaSource.
 * وفوق كذا يقيس طاقة الكلام في الصوت (للمزامنة التلقائية للترجمة) ويطلّع الترجمات المضمّنة في الملف.
 *
 * مكتوب بـ JavaScript عادي (بدون ?. و ??) عشان يشتغل على متصفحات التلفزيونات القديمة (Chromium 68).
 */
"use strict";

var LIBAV_FILE = "libav-6.0.0-shasha.js";
var DT = 0.05; // نفس دقة المزامنة في الواجهة (50ms)
var AHEAD = 75; // كم ثانية نجهّز قدّام مكان التشغيل
var AVDISCARD_ALL = 48;
var AV_SAMPLE_FMT_FLTP = 8;
var TEXT_SUBS = { subrip: 1, ass: 1, ssa: 1, webvtt: 1, mov_text: 1, text: 1 };

var lib = null;
var fmt = 0;
var inPkt = 0;
var media = null; // معلومات الملف
var src = null; // القارئ من السيرفر
var session = null; // التشغيل الحالي
var playhead = 0;
var wantSpeech = false;
var wantPcm = false; // نرسل الصوت نفسه (16kHz) للواجهة
var queue = Promise.resolve(); // نرتّب الأوامر وحدة وحدة

function post(msg, transfer) {
  self.postMessage(msg, transfer || []);
}

function log() {
  // console.log.apply(console, ["[engine]"].concat([].slice.call(arguments)));
}

function sleep(ms) {
  return new Promise(function (r) { setTimeout(r, ms); });
}

/* ───── الأرقام 64-bit تجي من libav.js كجزئين ───── */
var NOPTS_HI = -2147483648;
function i64(lo, hi) {
  if (hi === NOPTS_HI && lo === 0) return null;
  return hi * 4294967296 + (lo >>> 0);
}
function split64(v) {
  var hi = Math.floor(v / 4294967296);
  return [(v - hi * 4294967296) | 0, hi];
}

/* ───── قراءة الملف من السيرفر ─────
 * نقرأ للأمام بطلبات محدودة الحجم (bytes=pos-end، ١٢MB في الجوال)، ولو المكتبة طلبت مكان بعيد نفتح اتصال جديد.
 * ليش محدودة: Safari ما يوقف التحميل لما ما نقرأ، فطلب "لين آخر الملف" كان ينزّل الملف كله في الذاكرة
 * (ملف 1.4GB مع سرعة TorBox يعبّي ذاكرة الآيفون في دقيقة ويقفل الصفحة).
 * ونحتفظ بآخر القطع اللي أرسلناها عشان لو رجعت المكتبة خطوة لورا ما نحتاج اتصال جديد. */
var lowMemory = false; // الجوال: كاش ودفعات أصغر

function Source(url, size, headers, eager) {
  this.url = url;
  this.size = size;
  // ملف التشغيل: يكمل ينزّل قدّام بنفسه (اتصال واحد ورا الثاني بدون وقفة)، شوف stream تحت
  this.eager = !!eager;
  this.st = null;
  // خانات لازم تنرسل مع كل طلب (بعض الإضافات تطلب مفتاح، مثل X-ArabMedia-Key)
  this.headers = headers || null;
  this.conn = null; // {pos, reader, ctrl, left: Uint8Array|null}
  this.cache = []; // [{pos, data}]
  this.seq = 0; // كم قراءة متتالية (عشان نكبّر الدفعات)
  this.closed = false;
  this.timeout = 20000; // لو السيرفر علّق
  this.retries = 4;
}

Source.prototype.close = function () {
  this.closed = true;
  this.drop();
};

Source.prototype.drop = function () {
  var c = this.conn;
  this.conn = null;
  if (c) {
    try { c.ctrl.abort(); } catch (e) { /* ignore */ }
  }
  var st = this.st;
  this.st = null;
  if (st) {
    st.dead = true;
    try { if (st.ctrl) st.ctrl.abort(); } catch (e) { /* ignore */ }
    st.wake();
  }
};

/* ───── ملف التشغيل: نزّل قدّام بدون وقفة ─────
 * قبل: نطلب ١٢MB، وما نطلب اللي بعدها إلا لما المحرك يخلص يقرا الأولى (والمحرك يمشي بسرعة التشغيل)،
 * فكل ١٢MB فيها وقفة + وقت أول رد من السيرفر. ملف 4K (١٥ ميقابت) = كل ٦ ثواني وقفة، والنت يتعطل نصه.
 * الحين: نفس الطلبات المحدودة باتصال واحد، بس أول ما تخلص وحدة نطلب اللي بعدها على طول، ونحتفظ قدّام
 * لين حد معيّن (الجوال ١٦MB) وبعدها نوقف لين المحرك يقرا. */
Source.prototype.aheadLimit = function () {
  // التخزين قدّام في الجهاز (disk): دقايق كاملة (٧ دقايق من الملف، بين ٢٥٦MB و١٫٥GB) بدل الثواني
  if (this.st && this.st.disk && disk && disk.ok) {
    var need = media && media.duration > 0 && this.size > 0 ? this.size / media.duration : 2e6;
    return Math.min(disk.max || 1536 * MB, Math.max(256 * MB, need * 420));
  }
  // الآيباد ذاكرته أكبر: ٩٦MB قدّام (~٥٠ ثانية من 4K) عشان يعدّي وقفات السيرفر بدون ما يعلّق
  return (aheadMB || (lowMemory ? 16 : 48)) * MB;
};

/* ───── التخزين قدّام في الجهاز (تقرير الآيفون 0.4.47: ملف يحتاج ٣٫٢ ميقا/ث والسيرفر يعطي ٣٫٤) ─────
 * اللي ينزل من النت قدّام كان كله في الذاكرة (١٦–٩٦MB = ثواني)، فأي هبوط أو وقفة من السيرفر = تعليق.
 * الحين: أول جزء في الذاكرة (MEM)، والباقي يروح لملف في تخزين الموقع الخاص (OPFS) لين دقايق قدّام.
 * الترتيب: الذاكرة قبل الملف دايم؛ لو الملف فيه شي، كل اللي يوصل ينكتب بعده، والقراءة تسحب منه للذاكرة.
 * ملف واحد للمحرك (اتصال واحد)، ينمسح مع كل اتصال جديد (تقديم) ولما يتسكّر التشغيل. */
var MB = 1024 * 1024;
var disk = null; // {h, name, dir, ok}
var diskMem = function () { return (lowMemory ? 16 : 32) * MB; };

async function diskOpen() {
  if (disk) return disk;
  try {
    if (!self.navigator || !navigator.storage || !navigator.storage.getDirectory) return null;
    var root = await navigator.storage.getDirectory();
    var dir = await root.getDirectoryHandle("stream-cache", { create: true });
    // ملفات قديمة من تشغيل انقفل فجأة (اللي مفتوح في صفحة ثانية ما ينمسح، عادي)
    try {
      var old = [];
      for await (var key of dir.keys()) old.push(key);
      for (var i = 0; i < old.length; i++) await dir.removeEntry(old[i]).catch(function () {});
    } catch (e) { /* ignore */ }
    var name = "ahead-" + Date.now().toString(36) + ".bin";
    var fh = await dir.getFileHandle(name, { create: true });
    if (typeof fh.createSyncAccessHandle !== "function") return null;
    var h = await fh.createSyncAccessHandle();
    // ما ناخذ أكثر من نص المساحة الفاضية المسموحة للموقع
    var max = 1536 * MB;
    try {
      var est = await navigator.storage.estimate();
      if (est && est.quota) max = Math.min(max, Math.max(0, (est.quota - (est.usage || 0)) * 0.5));
    } catch (e) { /* ignore */ }
    if (max < 64 * MB) {
      try { h.close(); } catch (e) { /* ignore */ }
      dir.removeEntry(name).catch(function () {});
      log("disk off: no space");
      return null;
    }
    disk = { h: h, name: name, dir: dir, ok: true, max: max };
    log("disk on");
    await backOpen(dir, Math.min((lowMemory ? 192 : 320) * MB, Math.floor(max * 0.25)));
    return disk;
  } catch (e) {
    log("disk off", String((e && e.message) || e));
    return null;
  }
}

/* ───── اللي شفته قبل شوي (الرجوع لورا بدون نت) ─────
 * كل اللي قراه المحرك من ملف التشغيل ينكتب في ملف ثاني دائري (مكان البايت % الحجم)، فآخر دقيقة أو دقيقتين تبقى في الجهاز.
 * الرجوع داخلها يقرا منها، واللي نزل قدّام ما ينرمي: لما نوصل آخرها نكمل من نفس الاتصال. */
var back = null; // {h, name, dir, cap, from, to}

async function backOpen(dir, cap) {
  back = null;
  if (cap < 48 * MB) return;
  try {
    var name = "back-" + Date.now().toString(36) + ".bin";
    var fh = await dir.getFileHandle(name, { create: true });
    var h = await fh.createSyncAccessHandle();
    back = { h: h, name: name, dir: dir, cap: cap, from: 0, to: 0 };
  } catch (e) {
    log("back off", String((e && e.message) || e));
  }
}

function backClose() {
  var b = back;
  back = null;
  if (!b) return;
  try { b.h.close(); } catch (e) { /* ignore */ }
  b.dir.removeEntry(b.name).catch(function () {});
}

function backAdd(pos, data) {
  var b = back;
  if (!b || !data.length || data.length > b.cap) return;
  if (pos >= b.from && pos + data.length <= b.to) return;
  if (pos !== b.to) b.from = b.to = pos;
  try {
    var at = pos % b.cap;
    var first = Math.min(data.length, b.cap - at);
    if (b.h.write(data.subarray(0, first), { at: at }) !== first) throw new Error("short write");
    if (first < data.length && b.h.write(data.subarray(first), { at: 0 }) !== data.length - first) throw new Error("short write");
    b.to = pos + data.length;
    if (b.to - b.from > b.cap) b.from = b.to - b.cap;
  } catch (e) {
    log("back write failed", String((e && e.message) || e));
    backClose();
  }
}

function backGet(pos, want) {
  var b = back;
  if (!b || pos < b.from || pos >= b.to) return null;
  var n = Math.min(b.to - pos, Math.max(want, 512 * 1024));
  var buf = new Uint8Array(n);
  var at = pos % b.cap;
  var first = Math.min(n, b.cap - at);
  try {
    if (b.h.read(buf.subarray(0, first), { at: at }) !== first) return null;
    if (first < n && b.h.read(buf.subarray(first), { at: 0 }) !== n - first) return null;
  } catch (e) {
    return null;
  }
  return buf;
}

function diskClose() {
  backClose();
  var d = disk;
  disk = null;
  if (!d) return;
  try { d.h.close(); } catch (e) { /* ignore */ }
  d.dir.removeEntry(d.name).catch(function () {});
}

/** اللي وصل من النت: للذاكرة، أو لملف الجهاز لو الذاكرة امتلت (أو الملف فيه شي قبله) */
function stPush(st, data) {
  var d = st.disk;
  if (d && disk && disk.ok && (d.wpos > d.rpos || st.memQ + data.length > diskMem())) {
    try {
      var n = disk.h.write(data, { at: d.wpos });
      if (n !== data.length) throw new Error("short write");
      d.wpos += data.length;
      st.queued += data.length;
      st.end += data.length;
      return;
    } catch (e) {
      // المساحة خلصت أو أي مشكلة: نرجّع اللي في الملف للذاكرة ونكمّل بالذاكرة بس
      log("disk write failed", String((e && e.message) || e));
      diskRefill(st, Infinity);
      st.disk = null;
      disk.ok = false;
    }
  }
  st.chunks.push(data);
  st.memQ += data.length;
  st.queued += data.length;
  st.end += data.length;
}

/** يسحب من ملف الجهاز للذاكرة لين يصير فيها need بايت (أو يخلص الملف) */
function diskRefill(st, need) {
  var d = st.disk;
  if (!d || !disk || d.rpos >= d.wpos) return;
  while (st.memQ < need && d.rpos < d.wpos) {
    var n = Math.min(d.wpos - d.rpos, need === Infinity ? d.wpos - d.rpos : Math.max(need - st.memQ, 4 * MB));
    var buf = new Uint8Array(n);
    var got = 0;
    try {
      got = disk.h.read(buf, { at: d.rpos });
    } catch (e) {
      got = 0;
    }
    if (!got) {
      // ما نقدر نقرا اللي كتبناه: نرمي التخزين (الاتصال يرجع من مكان القراءة)
      log("disk read failed");
      st.dead = true;
      st.wake();
      return;
    }
    st.chunks.push(got === n ? buf : buf.subarray(0, got));
    st.memQ += got;
    d.rpos += got;
  }
  if (d.rpos >= d.wpos) {
    d.rpos = d.wpos = 0;
    try { disk.h.truncate(0); } catch (e) { /* ignore */ }
  }
}

function raceTimeout(p, ms) {
  var timer;
  var w = p.then(function (v) { clearTimeout(timer); return v; }, function (e) { clearTimeout(timer); throw e; });
  // لو خسر السباق وبعدين انقطع (قطعنا الطلب): لا يطلع خطأ "ما أحد مسكه"
  w.catch(function () {});
  return Promise.race([w, new Promise(function (_r, rej) { timer = setTimeout(function () { rej(new Error("timeout")); }, ms); })]);
}

Source.prototype.stream = function (pos) {
  this.drop();
  var st = { pos: pos, end: pos, chunks: [], queued: 0, memQ: 0, disk: null, done: false, err: null, dead: false, ctrl: null, waiters: [], drains: [] };
  if (disk && disk.ok) {
    st.disk = { rpos: 0, wpos: 0 };
    try { disk.h.truncate(0); } catch (e) { /* ignore */ }
  }
  st.wake = function () {
    var w = st.waiters;
    st.waiters = [];
    for (var i = 0; i < w.length; i++) w[i]();
  };
  st.drained = function () {
    var w = st.drains;
    st.drains = [];
    for (var i = 0; i < w.length; i++) w[i]();
  };
  this.st = st;
  log("open", pos);
  this.pump(st);
  return st;
};

Source.prototype.pump = async function (st) {
  var span = (lowMemory ? 12 : 32) * 1024 * 1024;
  var self_ = this;
  var full = function () { return !st.dead && st.queued >= self_.aheadLimit(); };
  var room = function () { return new Promise(function (r) { st.drains.push(r); }); };
  // تقرير فيصل (آيباد، 4K من aiostreams.stremio.ru): السيرفر يوقف يرسل ٣٠-٤٥ ثانية أحيانًا. كنا ننتظر ٢٠ ثانية
  // وبعدين نرمي كل اللي تحمّل قدّام ونبدأ من مكان المحرك. الحين: ٨ ثواني بدون شي = نقطع ونطلب من نفس المكان
  // (اللي تحمّل يبقى)، ولو تكرر مرتين نطلب رابط جديد من الإضافة (سيرفر ديبرد ثاني غالبًا)، ونستسلم بعد ٦
  var STALL = 8000;
  var fails = 0;
  var lastGot = -1;
  for (;;) {
    if (st.dead || this.closed) break;
    if (this.size > 0 && st.end >= this.size) break;
    while (full()) await room();
    if (st.dead) break;
    var start = st.end;
    var got = 0;
    var whole = false;
    try {
      // فشلتين، أو طلب ما جاب ولا بايت: رابط جديد من الإضافة (الرابط القديم غالبًا مات)
      if ((fails >= 2 || (fails >= 1 && lastGot === 0)) && this.origin) await this.relink(st);
      var stop = this.size > 0 ? Math.min(this.size - 1, start + span - 1) : -1;
      var headers = { Range: "bytes=" + start + "-" + (stop >= 0 ? stop : "") };
      if (this.headers) for (var k in this.headers) if (Object.prototype.hasOwnProperty.call(this.headers, k)) headers[k] = this.headers[k];
      st.ctrl = new AbortController();
      netReqs++;
      var res = await raceTimeout(fetch(this.url, { headers: headers, signal: st.ctrl.signal, cache: "no-store" }), fails ? STALL + 4000 : this.timeout);
      if (res.status !== 206 && !(res.status === 200 && start === 0)) throw new Error("HTTP " + res.status);
      if (!res.body) throw new Error("no body");
      whole = res.status === 200;
      var reader = res.body.getReader();
      try {
        for (;;) {
          // قدّام كفاية: نوقف نقرا (Safari يكمل يحمّل الطلب نفسه بس، وحجمه محدود)
          while (full()) await room();
          if (st.dead) break;
          var w0 = Date.now();
          var r = await raceTimeout(reader.read(), STALL);
          if (r.done || st.dead) break;
          var data = r.value;
          // سرعة النت الحقيقية: بس الوقت اللي ننتظر فيه النت (مو وقت ما وقفنا لأننا قدّام كفاية)
          netBusy += Date.now() - w0;
          netBusyBytes += data.length;
          stPush(st, data);
          got += data.length;
          netBytes += data.length;
          fails = 0;
          st.wake();
        }
      } finally {
        try { reader.cancel().catch(function () {}); } catch (e) { /* ignore */ }
        try { st.ctrl.abort(); } catch (e) { /* ignore */ }
      }
      if (whole || st.dead) break;
      // السيرفر قفل الطلب بدون ما يرسل شي
      if (!got) throw new Error("empty range");
    } catch (e) {
      lastGot = got;
      try { if (st.ctrl) st.ctrl.abort(); } catch (e2) { /* ignore */ }
      if (st.dead) break;
      // HTTP 4xx (الرابط انتهى/مرفوض): نجرب رابط جديد على طول
      var msgE = String((e && e.message) || e);
      if (/^HTTP 4/.test(msgE)) fails = Math.max(fails, 2);
      fails++;
      netStalls++;
      log("pump stall", fails, msgE, st.end);
      if (fails > 6) {
        st.err = e;
        break;
      }
      // حمّلنا شي من هالطلب قبل ما يوقف: نكمل على طول من وين وقفنا
      if (!got) await sleep(Math.min(1500, 300 * fails));
    }
  }
  st.done = true;
  st.wake();
};

/** رابط جديد من الإضافة (AIOStreams/الديبرد يعطي سيرفر ثاني غالبًا): نفس الملف (نفس الحجم) بس */
Source.prototype.relink = async function (st) {
  var ctrl = new AbortController();
  try {
    var headers = { Range: "bytes=0-0" };
    if (this.headers) for (var k in this.headers) if (Object.prototype.hasOwnProperty.call(this.headers, k)) headers[k] = this.headers[k];
    var res = await raceTimeout(fetch(this.origin, { headers: headers, signal: ctrl.signal, cache: "no-store" }), 12000);
    var total = 0;
    var cr = res.headers.get("content-range");
    if (cr && /\/(\d+)$/.test(cr)) total = Number(/\/(\d+)$/.exec(cr)[1]);
    if (!total && res.status === 200) total = Number(res.headers.get("content-length")) || 0;
    try { if (res.body) res.body.cancel().catch(function () {}); } catch (e) { /* ignore */ }
    if (res.ok && res.url && (!this.size || !total || total === this.size)) {
      if (res.url !== this.url) netRelinks++;
      log("relink", res.url !== this.url, st.end);
      this.url = res.url;
    }
  } catch (e) {
    log("relink failed", String((e && e.message) || e));
  } finally {
    try { ctrl.abort(); } catch (e) { /* ignore */ }
  }
};

/* ───── ملف منزّل في الجهاز (التنزيلات): نقرا من الملف نفسه بدل النت ───── */
function BlobSource(blob) {
  Source.call(this, "blob:", blob.size, null, false);
  this.blob = blob;
}
BlobSource.prototype = Object.create(Source.prototype);
BlobSource.prototype.constructor = BlobSource;
BlobSource.prototype.read = async function (pos, want) {
  if (this.closed) throw new Error("closed");
  if (pos >= this.size) throw new Error("eof");
  var n = Math.min(this.size - pos, Math.max(want, 1024 * 1024));
  var t0 = Date.now();
  var buf = new Uint8Array(await this.blob.slice(pos, pos + n).arrayBuffer());
  this.readBytes = (this.readBytes || 0) + n;
  // نحسبه "نت" سريع: عشان التشغيل ما يحسب إن النت بطيء ويوقف السماع قدّام
  netBusy += Math.max(1, Date.now() - t0);
  netBusyBytes += n;
  netBytes += n;
  return buf;
};

/** يشيل n بايت من أول اللي نزل (ويرجعها لو keep) */
Source.prototype.takeFrom = function (st, n, keep) {
  if (keep) diskRefill(st, n);
  var out = keep && st.chunks.length && st.chunks[0].length >= n ? null : keep ? new Uint8Array(n) : null;
  var o = 0;
  while (o < n && st.chunks.length) {
    var c = st.chunks[0];
    var m = Math.min(c.length, n - o);
    if (keep) {
      if (out) out.set(c.subarray(0, m), o);
      else out = c.subarray(0, m);
    }
    if (m === c.length) st.chunks.shift();
    else st.chunks[0] = c.subarray(m);
    o += m;
    st.memQ -= m;
  }
  // تقديم لقدّام داخل اللي نزل في الجهاز: نتخطاه بدون ما نقراه
  var d = st.disk;
  if (!keep && o < n && d && d.wpos > d.rpos) {
    var skip = Math.min(n - o, d.wpos - d.rpos);
    d.rpos += skip;
    o += skip;
    if (d.rpos >= d.wpos) {
      d.rpos = d.wpos = 0;
      try { if (disk) disk.h.truncate(0); } catch (e) { /* ignore */ }
    }
  }
  st.pos += o;
  st.queued -= o;
  st.drained();
  return out;
};

Source.prototype.readStream = async function (pos, want) {
  var st = this.st;
  // الطلب الحالي ينفع لو المكان داخل اللي نزل أو بعده بشوي
  // (لو قدّام داخل اللي نزل، حتى لو بعيد، نتخطى له بدون اتصال جديد)
  var far = !st || st.dead || pos < st.pos || pos - st.end > 3 * 1024 * 1024;
  // قراءة بعيدة والتنزيل قدّام فيه كثير: غالبًا المكتبة تقرا الفهرس (مثلًا آخر ملف mkv وقت التقديم)، فنجيبها
  // بطلب صغير لحاله وما نرمي اللي نزل. لو كمّلت تقرا من هناك (تقديم حقيقي برا اللي نزل) نبدأ التنزيل من هناك
  if (far && st && !st.dead && pos > st.end && st.queued > 8 * MB) {
    var sd = this.side;
    if (!sd || pos !== sd.next) sd = this.side = { next: pos, bytes: 0, count: 0 };
    if (sd.bytes < 2 * MB && sd.count < 3) {
      var got = await this.readSide(pos, want);
      sd.next = pos + got.length;
      sd.bytes += got.length;
      sd.count++;
      return got;
    }
  }
  if (!far && pos - st.pos > 16 * MB) {
    var pk = this.side;
    if (!pk || pos !== pk.next) pk = this.side = { next: pos, bytes: 0, count: 0 };
    if (pk.bytes < 2 * MB && pk.count < 3) {
      var seenAhead = this.peek(st, pos, Math.max(want, 256 * 1024));
      if (seenAhead) {
        pk.next = pos + seenAhead.length;
        pk.bytes += seenAhead.length;
        pk.count++;
        return seenAhead;
      }
    }
  }
  this.side = null;
  if (far) {
    st = this.stream(pos);
    this.seq = 0;
  } else {
    this.seq++;
  }
  var left = this.size > 0 ? this.size - pos : Infinity;
  var target = Math.min(left, Math.max(want, this.seq > 3 ? (lowMemory ? 1024 * 1024 : 2 * 1024 * 1024) : 256 * 1024));
  for (;;) {
    if (st.dead || this.closed) throw new Error("closed");
    if (st.pos < pos) this.takeFrom(st, Math.min(pos - st.pos, st.queued), false);
    if (st.pos === pos && (st.queued >= target || (st.done && st.queued > 0))) break;
    if (st.done) throw st.err || new Error("eof");
    // التنزيل نفسه يعيد الاتصال ويطلب رابط جديد لحاله (pump)، فما نستعجل: لو قطعنا هنا نرمي كل اللي تحمّل قدّام
    await raceTimeout(new Promise(function (r) { st.waiters.push(r); }), 90000);
  }
  var out = this.takeFrom(st, Math.min(target, st.queued), true);
  if (out) backAdd(pos, out);
  this.remember(pos, out);
  return out;
};

/** يقرا من ملف التخزين قدّام بدون ما يستهلك شي */
Source.prototype.peek = function (st, pos, want) {
  var d = st.disk;
  var off = pos - st.pos - st.memQ;
  if (!d || !disk || off < 0 || pos >= st.end) return null;
  var n = Math.min(want, d.wpos - d.rpos - off);
  if (!(n > 0)) return null;
  var buf = new Uint8Array(n);
  try {
    var got = disk.h.read(buf, { at: d.rpos + off });
    return got ? (got === n ? buf : buf.subarray(0, got)) : null;
  } catch (e) {
    return null;
  }
};

/** طلب صغير لحاله (ما يمس التنزيل قدّام) */
Source.prototype.readSide = async function (pos, want) {
  var n = Math.min(this.size > 0 ? this.size - pos : Infinity, Math.max(want, 256 * 1024));
  if (!(n > 0)) throw new Error("eof");
  var headers = { Range: "bytes=" + pos + "-" + (pos + n - 1) };
  if (this.headers) for (var k in this.headers) if (Object.prototype.hasOwnProperty.call(this.headers, k)) headers[k] = this.headers[k];
  var ctrl = new AbortController();
  netReqs++;
  try {
    var res = await raceTimeout(fetch(this.url, { headers: headers, signal: ctrl.signal, cache: "no-store" }), 15000);
    if (res.status !== 206 && !(res.status === 200 && pos === 0)) throw new Error("HTTP " + res.status);
    var buf = new Uint8Array(await raceTimeout(res.arrayBuffer(), 20000));
    if (res.status === 200) buf = buf.subarray(0, n);
    log("side read", pos, buf.length);
    return buf;
  } catch (e) {
    try { ctrl.abort(); } catch (e2) { /* ignore */ }
    throw e;
  }
};

Source.prototype.open = function (pos) {
  this.drop();
  var ctrl = new AbortController();
  var self_ = this;
  var span = (lowMemory ? 12 : 32) * 1024 * 1024;
  var end = this.size > 0 ? Math.min(this.size - 1, pos + span - 1) : -1;
  var conn = { pos: pos, end: end, reader: null, ctrl: ctrl, left: null, ready: null };
  var range = "bytes=" + pos + "-" + (end >= 0 ? end : "");
  var headers = { Range: range };
  if (this.headers) for (var k in this.headers) if (Object.prototype.hasOwnProperty.call(this.headers, k)) headers[k] = this.headers[k];
  netReqs++;
  conn.ready = fetch(this.url, { headers: headers, signal: ctrl.signal, cache: "no-store" }).then(function (res) {
    if (res.status !== 206 && !(res.status === 200 && pos === 0)) throw new Error("HTTP " + res.status);
    // السيرفر تجاهل الحد وأرسل الملف كامل: نعتبر الاتصال مفتوح لآخر الملف
    if (res.status === 200) conn.end = -1;
    if (!res.body) throw new Error("no body");
    conn.reader = res.body.getReader();
  });
  this.conn = conn;
  log("open", pos);
  return conn;
};

/** يقرأ قطعة من الاتصال (مع مهلة لو السيرفر علّق) */
Source.prototype.chunk = function (conn) {
  var wait = this.timeout;
  if (conn.left) {
    var l = conn.left;
    conn.left = null;
    return Promise.resolve(l);
  }
  return conn.ready.then(function () {
    var timer;
    return Promise.race([
      conn.reader.read().then(function (r) { clearTimeout(timer); return r.done ? null : r.value; }),
      new Promise(function (_r, rej) { timer = setTimeout(function () { rej(new Error("timeout")); }, wait); }),
    ]);
  });
};

Source.prototype.fromCache = function (pos) {
  for (var i = this.cache.length - 1; i >= 0; i--) {
    var c = this.cache[i];
    if (pos >= c.pos && pos < c.pos + c.data.length) return c.data.subarray(pos - c.pos);
  }
  return null;
};

Source.prototype.remember = function (pos, data) {
  this.cache.push({ pos: pos, data: data });
  var total = 0;
  for (var i = this.cache.length - 1; i >= 0; i--) {
    total += this.cache[i].data.length;
    if (total > (lowMemory ? 4 : 12) * 1024 * 1024) {
      this.cache.splice(0, i);
      break;
    }
  }
};

/** يرجّع بيانات تبدأ من pos (طولها على الأقل want لو الملف ما خلص) */
/** كم وصلنا من النت (يطلع للمستخدم وقت التحميل عشان نعرف وين التأخير) */
var netBytes = 0;
var netReqs = 0;
var aheadMB = 0; // من open (الآيباد أكبر)
var netStalls = 0; // كم مرة وقف السيرفر وعدنا الاتصال
var netRelinks = 0; // كم مرة أخذنا رابط جديد من الإضافة
var netBusy = 0; // ملّي ثانية انتظرنا فيها النت (ملف التشغيل)
var netBusyBytes = 0;
var netRate = 0; // بايت/ث (متوسط متحرك)

/** النت يلحق على الملف بفرق كبير؟ (لو لا، ما نسمع قدّام: يسحب من نفس النت اللي يحتاجه التشغيل) */
function netRoomy() {
  if (!media || !src || !(media.duration > 0) || !(src.size > 0) || !netRate) return true;
  var need = src.size / media.duration;
  return netRate >= need * 2.2;
}

Source.prototype.read = async function (pos, want) {
  var cached = this.fromCache(pos);
  // بدون نسخ: libav ينسخ البيانات لذاكرته بنفسه، والنسخ الزايدة كانت تعبّي ذاكرة الجوال
  if (cached && cached.length >= Math.min(want, 65536)) return cached;
  // أول الملف وآخره محفوظين في الجهاز من مرة سابقة؟
  var kept = pcGet(pos);
  if (kept && (kept.length >= Math.min(want, 65536) || (this.size > 0 && pos + kept.length >= this.size))) return kept;
  // من اللي شفته قبل شوي (رجع لورا): بدون نت
  var seen = this.eager ? backGet(pos, want) : null;
  if (seen) return seen;
  var attempt = 0;
  for (;;) {
    if (this.closed) throw new Error("closed");
    try {
      var got = this.eager ? await this.readStream(pos, want) : await this.readNet(pos, want);
      // (ملف السماع قدّام ما ينحسب: عشان "وصل شي من النت" يعني ملف التشغيل نفسه)
      pcPut(pos, got);
      return got;
    } catch (e) {
      // طلب صغير لحاله فشل: ما نرمي التنزيل قدّام
      if (!this.side) this.drop();
      else this.side = null;
      if (this.closed || ++attempt > this.retries) throw e;
      log("retry", pos, String(e));
      await sleep(400 * attempt);
    }
  }
};

Source.prototype.readNet = async function (pos, want) {
  var conn = this.conn;
  // الاتصال الحالي ينفع لو كان قبل المكان المطلوب بشوي (نرمي الفرق)
  if (!conn || conn.pos > pos || pos - conn.pos > 3 * 1024 * 1024) {
    conn = this.open(pos);
    this.seq = 0;
  } else {
    this.seq++;
  }
  while (conn.pos < pos) {
    var skip = await this.chunk(conn);
    if (!skip) {
      // خلص الطلب قبل المكان المطلوب: نفتح طلب جديد من المكان نفسه
      conn = this.open(pos);
      this.seq = 0;
      break;
    }
    var need = pos - conn.pos;
    if (skip.length > need) {
      conn.left = skip.subarray(need);
      conn.pos = pos;
    } else {
      conn.pos += skip.length;
    }
  }
  // أول قراءات (رأس الملف) صغيرة وسريعة، وبعدها نكبّر الدفعة
  var target = Math.min(this.size - pos, Math.max(want, this.seq > 3 ? (lowMemory ? 1024 * 1024 : 2 * 1024 * 1024) : 256 * 1024));
  var parts = [];
  var got = 0;
  while (got < target) {
    var c = await this.chunk(conn);
    if (!c) {
      // خلص الطلب المحدود: نكمل بطلب جديد من بعده (إلا لو وصلنا آخر الملف)
      if (conn.end >= 0 && pos + got < this.size) {
        conn = this.open(pos + got);
        continue;
      }
      break;
    }
    if (got + c.length > target && got >= want) {
      var take = target - got;
      parts.push(c.subarray(0, take));
      conn.left = c.subarray(take);
      got += take;
      break;
    }
    parts.push(c);
    got += c.length;
  }
  if (!got) throw new Error("eof");
  var out = parts.length === 1 ? parts[0] : new Uint8Array(got);
  if (parts.length > 1) {
    var o = 0;
    for (var i = 0; i < parts.length; i++) {
      out.set(parts[i], o);
      o += parts[i].length;
    }
  }
  conn.pos = pos + got;
  this.remember(pos, out);
  return out;
};

/* ───── البث المباشر (قنوات ومباريات) ─────
 * Safari ما يعرض صورة HEVC داخل TS أبد (Apple قالت ما راح تدعمه)، فيشغّل الصوت والشاشة سوداء.
 * هنا نقرأ البث باتصال واحد (القنوات غالبًا تسمح باتصال واحد) ونحطه بمكانه من أول البث، والمحرك
 * يقرأ منه كأنه ملف كبير. اللي قرأناه وراح نمسحه (الذاكرة)، ولو المشغّل وقف (إيقاف مؤقت) نوقف السحب. */
var LIVE_SIZE = 1099511627776; // ١ تيرا: "حجم" وهمي، البث ما له نهاية
function LiveSource(url, headers) {
  this.url = url;
  this.size = LIVE_SIZE;
  this.headers = headers || null;
  this.chunks = []; // [{pos, data}]
  this.base = 0; // أول بايت عندنا
  this.end = 0; // آخر بايت وصل
  this.readPos = 0; // أبعد مكان قرأه المحرك
  this.done = false;
  this.err = null;
  this.closed = false;
  this.waiters = [];
  this.ctrl = new AbortController();
  this.first = null; // أول البايتات (نعرف منها لو هو قائمة HLS مو بث)
  this.pump();
}
LiveSource.prototype.keep = function () {
  return (lowMemory ? 8 : 24) * 1024 * 1024;
};
LiveSource.prototype.wake = function () {
  var w = this.waiters;
  this.waiters = [];
  for (var i = 0; i < w.length; i++) w[i]();
};
LiveSource.prototype.pump = async function () {
  var self_ = this;
  try {
    var headers = {};
    if (this.headers) for (var k in this.headers) if (Object.prototype.hasOwnProperty.call(this.headers, k)) headers[k] = this.headers[k];
    netReqs++;
    var res = await fetch(this.url, { headers: headers, signal: this.ctrl.signal, cache: "no-store" });
    if (!res.ok) throw new Error("HTTP " + res.status);
    if (!res.body) throw new Error("no body");
    var reader = res.body.getReader();
    for (;;) {
      // ما أحد يقرأ (المشغّل موقّف): نوقف السحب لين يكمل، بدل ما الذاكرة تتعبى
      while (!this.closed && this.end - this.readPos > this.keep() * 2) await sleep(200);
      if (this.closed) break;
      var timer;
      var r = await Promise.race([
        reader.read(),
        new Promise(function (_r, rej) { timer = setTimeout(function () { rej(new Error("timeout")); }, 20000); }),
      ]);
      clearTimeout(timer);
      if (r.done) break;
      var data = r.value;
      if (!this.first) this.first = data.subarray(0, Math.min(16, data.length));
      this.chunks.push({ pos: this.end, data: data });
      this.end += data.length;
      netBytes += data.length;
      this.trim();
      this.wake();
    }
    try { reader.cancel(); } catch (e) { /* ignore */ }
  } catch (e) {
    if (!self_.closed) self_.err = e;
  }
  this.done = true;
  this.wake();
};
/** نمسح اللي قرأناه من زمان (نخلي شوي ورا لأن المحرك أحيانًا يرجع يقرأ اللي قبل بشوي) */
LiveSource.prototype.trim = function () {
  var limit = this.readPos - this.keep();
  while (this.chunks.length > 1 && this.chunks[0].pos + this.chunks[0].data.length < limit) {
    var c = this.chunks.shift();
    this.base = c.pos + c.data.length;
  }
};
LiveSource.prototype.close = function () {
  this.closed = true;
  try { this.ctrl.abort(); } catch (e) { /* ignore */ }
  this.wake();
};
LiveSource.prototype.read = async function (pos, want) {
  want = Math.max(1, Math.min(want || 65536, 1024 * 1024));
  for (;;) {
    if (this.closed) throw new Error("closed");
    // المحرك يدوّر على آخر "الملف" عشان يعرف المدة: نعطيه أصفار (ما فيها شي) بدل ما ينتظر للأبد
    if (pos > this.end + 64 * 1024 * 1024) return new Uint8Array(Math.min(want, 256 * 1024));
    if (pos < this.base) throw new Error("live data gone");
    if (pos < this.end) {
      var stop = Math.min(this.end, pos + Math.max(want, 64 * 1024));
      var out = new Uint8Array(stop - pos);
      var o = 0;
      for (var i = 0; i < this.chunks.length && o < out.length; i++) {
        var c = this.chunks[i];
        var cEnd = c.pos + c.data.length;
        if (cEnd <= pos + o) continue;
        var from = pos + o - c.pos;
        var n = Math.min(c.data.length - from, out.length - o);
        out.set(c.data.subarray(from, from + n), o);
        o += n;
      }
      if (pos + out.length > this.readPos) this.readPos = pos + out.length;
      return out;
    }
    if (this.done) throw this.err || new Error("live ended");
    var self_ = this;
    await new Promise(function (r) { self_.waiters.push(r); });
  }
};

/* ───── أول الملف وآخره في الجهاز (IndexedDB) ─────
 * فتح الملف يقرا أوله (المعلومات وأول المقاطع، لين ٢.٥MB) وآخره (فهرس الأماكن في MKV) قبل ما يوصل للمكان،
 * يعني ٣ طلبات ورا بعض للسيرفر. نحفظ هذي الأجزاء، فلما تكمّل الحلقة بعدين نحتاج طلب واحد بس. */
var PC_HEAD = 4 * 1024 * 1024;
var PC_TAIL = 3 * 1024 * 1024;
var PC_MAX = 25; // كم ملف نتذكر
var pc = null; // {key, size, spans: [{pos, data}], dirty}

function pcDb() {
  return new Promise(function (res, rej) {
    var r = indexedDB.open("shasha-engine", 1);
    r.onupgradeneeded = function () { r.result.createObjectStore("heads"); };
    r.onsuccess = function () { res(r.result); };
    r.onerror = function () { rej(r.error); };
  });
}

async function pcLoad(key, size) {
  pc = key ? { key: key, size: size, spans: [], dirty: false } : null;
  if (!pc || typeof indexedDB === "undefined") return;
  try {
    var db = await pcDb();
    var rec = await new Promise(function (res) {
      var g = db.transaction("heads", "readonly").objectStore("heads").get(key);
      g.onsuccess = function () { res(g.result || null); };
      g.onerror = function () { res(null); };
    });
    db.close();
    if (rec && rec.spans && pc && pc.key === key) {
      pc.spans = rec.spans.map(function (x) { return { pos: x.pos, data: new Uint8Array(x.data) }; });
      log("kept", pc.spans.length);
    }
  } catch (e) { /* بدون ذاكرة */ }
}

function pcGet(pos) {
  if (!pc) return null;
  for (var i = 0; i < pc.spans.length; i++) {
    var x = pc.spans[i];
    if (pos >= x.pos && pos < x.pos + x.data.length) return x.data.subarray(pos - x.pos);
  }
  return null;
}

function pcCovered(a, b) {
  for (var i = 0; i < pc.spans.length; i++) {
    var x = pc.spans[i];
    if (a >= x.pos && b <= x.pos + x.data.length) return true;
  }
  return false;
}

function pcPut(pos, data) {
  if (!pc || !data || !data.length) return;
  var end = pos + data.length;
  var parts = [];
  if (pos < PC_HEAD) parts.push([pos, Math.min(end, PC_HEAD)]);
  if (pc.size > 0 && end > pc.size - PC_TAIL) parts.push([Math.max(pos, pc.size - PC_TAIL), end]);
  for (var i = 0; i < parts.length; i++) {
    var a = parts[i][0], b = parts[i][1];
    if (b <= a || pcCovered(a, b)) continue;
    pc.spans.push({ pos: a, data: data.slice(a - pos, b - pos) });
    pc.dirty = true;
  }
}

async function pcSave() {
  if (!pc || !pc.dirty || typeof indexedDB === "undefined") return;
  pc.dirty = false;
  var key = pc.key;
  var rec = { at: Date.now(), spans: pc.spans.map(function (x) { return { pos: x.pos, data: x.data.slice().buffer }; }) };
  try {
    var db = await pcDb();
    await new Promise(function (res) {
      var tx = db.transaction("heads", "readwrite");
      var store = tx.objectStore("heads");
      store.put(rec, key);
      // نخلي آخر PC_MAX ملفات بس
      var all = store.openCursor();
      var list = [];
      all.onsuccess = function () {
        var c = all.result;
        if (c) { list.push({ k: c.key, at: (c.value && c.value.at) || 0 }); c.continue(); return; }
        list.sort(function (x, y) { return y.at - x.at; });
        for (var i = PC_MAX; i < list.length; i++) store.delete(list[i].k);
      };
      tx.oncomplete = res;
      tx.onerror = res;
      tx.onabort = res;
    });
    db.close();
  } catch (e) { /* ignore */ }
}

/* ───── تحميل المكتبة وفتح الملف ───── */

async function loadLib(base) {
  if (lib) return lib;
  self.LibAV = { base: base };
  importScripts(base + "/" + LIBAV_FILE);
  lib = await self.LibAV.LibAV({ noworker: true, base: base });
  lib.av_log_set_level_sync(self.__dbgLog || 16); // أخطاء بس
  lib.onblockread = function (name, pos, len) {
    var from = name === "scan" ? scanSrc : src;
    if (!from) return;
    return from.read(pos, len).then(
      function (data) { return lib.ff_block_reader_dev_send(name, pos, data); },
      function (err) { return lib.ff_block_reader_dev_send(name, pos, null, { error: err }); }
    );
  };
  lib.onwrite = function (_name, pos, data) {
    if (session && session.out) session.out.write(pos, data);
  };
  return lib;
}

function codecName(id) {
  return lib.avcodec_get_name_sync(id);
}

function hex2(n) {
  return (n < 16 ? "0" : "") + n.toString(16);
}

/** نص الترميز اللي يحتاجه MediaSource (avc1.640029 أو hvc1.2.4.L153.B0) من بيانات الملف */
function videoCodecString(name, extradata, profile, level) {
  if (name === "h264") {
    if (extradata && extradata.length > 4 && extradata[0] === 1)
      return "avc1." + hex2(extradata[1]) + hex2(extradata[2]) + hex2(extradata[3]);
    var p = { 66: "4200", 77: "4d40", 88: "5800", 100: "6400", 110: "6e00", 122: "7a00", 244: "f400" }[profile] || "6400";
    return "avc1." + p + hex2(level > 0 ? level : 40);
  }
  if (name === "hevc") {
    if (extradata && extradata.length > 22 && extradata[0] === 1) {
      var b = extradata;
      var space = ["", "A", "B", "C"][b[1] >> 6];
      var tier = (b[1] >> 5) & 1 ? "H" : "L";
      var prof = b[1] & 31;
      // أعلام التوافق مقلوبة البتات حسب المواصفة
      var compat = ((b[2] << 24) | (b[3] << 16) | (b[4] << 8) | b[5]) >>> 0;
      var rev = 0;
      for (var i = 0; i < 32; i++) if (compat & (1 << i)) rev |= 1 << (31 - i);
      var cons = [b[6], b[7], b[8], b[9], b[10], b[11]];
      while (cons.length && cons[cons.length - 1] === 0) cons.pop();
      var s = "hvc1." + space + prof + "." + (rev >>> 0).toString(16).toUpperCase() + "." + tier + b[12];
      for (var k = 0; k < cons.length; k++) s += "." + cons[k].toString(16).toUpperCase();
      return s;
    }
    var main10 = profile === 2;
    return main10 ? "hvc1.2.4.L" + (level > 0 ? level : 120) + ".B0" : "hvc1.1.6.L" + (level > 0 ? level : 120) + ".B0";
  }
  return name;
}

/**
 * البث: المحرك ما فيه فك صورة (ينسخها بس)، فيحدد نوع الصوت بالتجربة لين يقرأ "حد الفحص" كامل. والبث يوصل بسرعة
 * التشغيل، فحد ثابت كبير = انتظار طويل (٣ ميقا في قناة 2Mbps = ١١ ثانية). فنقيس سرعة البث أول ثانية ونخلي الحد
 * حوالي ثانيتين منه. لو ما لقينا أول صورة كاملة (معلومات الصورة)، نعيد بحد أكبر (اللي وصل محفوظ، فالإعادة سريعة).
 */
async function openLive() {
  var t0 = Date.now();
  var e0 = src.end;
  while (Date.now() - t0 < 1000 && !src.done) await sleep(50);
  var rate = Math.max(1, src.end - e0);
  var size = Math.min(3000000, Math.max(400000, Math.round(rate * 2)));
  for (var attempt = 0; ; attempt++) {
    var opts = lib.av_dict_set_js_sync(0, "probesize", String(size), 0);
    opts = lib.av_dict_set_js_sync(opts, "analyzeduration", "4000000", 0);
    // آخر "الملف" ما له معنى في البث (كان يقرأ ٣٠ ميقا أصفار يدوّر فيها على المدة)
    opts = lib.av_dict_set_js_sync(opts, "skip_estimate_duration_from_pts", "1", 0);
    fmt = await lib.avformat_open_input_js("in", 0, opts);
    if (!fmt) throw new Error("open failed");
    var r = await lib.avformat_find_stream_info(fmt, 0);
    if (r < 0) throw new Error("stream info failed");
    var ok = true;
    var n = lib.AVFormatContext_nb_streams_sync(fmt);
    for (var i = 0; i < n; i++) {
      var par = lib.AVStream_codecpar_sync(lib.AVFormatContext_streams_a_sync(fmt, i));
      if (lib.AVCodecParameters_codec_type_sync(par) !== 0) continue;
      if (!(lib.AVCodecParameters_width_sync(par) > 0) || !(lib.AVCodecParameters_extradata_size_sync(par) > 0)) ok = false;
    }
    if (self.__dbgLog) post({ t: "dbg", msg: "live open " + (Date.now() - t0) + "ms probe=" + size + " ok=" + ok + " read=" + src.readPos });
    if (ok || size >= 3000000 || attempt >= 2) return;
    lib.avformat_close_input_js_sync(fmt);
    fmt = 0;
    size = Math.min(3000000, size * 3);
  }
}

async function openFile(msg) {
  await loadLib(msg.base);
  if (src) src.close();
  var live = !!msg.live;
  if (live) {
    pc = null;
    src = new LiveSource(msg.url, msg.headers);
    // أول البث: لو هو قائمة HLS (نص) مو بث TS، المحرك ما يقدر عليه (الواجهة تشغّله بـ hls.js)
    var waited = 0;
    while (!src.first && !src.done && waited < 20000) { await sleep(50); waited += 50; }
    if (src.first && String.fromCharCode.apply(null, Array.prototype.slice.call(src.first, 0, 7)) === "#EXTM3U") throw new Error("hls");
    if (!src.first && src.err) throw src.err;
  } else {
    if (msg.file) {
      src = new BlobSource(msg.file);
    } else {
      await pcLoad(msg.cacheKey, msg.size);
      // التخزين قدّام في الجهاز (مو للبث المباشر)
      if (!msg.live && msg.disk !== false) await diskOpen();
      src = new Source(msg.url, msg.size, msg.headers, true);
    }
    // الرابط الأصلي من الإضافة (لو السيرفر وقف نطلب منه رابط جديد)
    src.origin = msg.origin && msg.origin !== msg.url ? msg.origin : null;
    aheadMB = msg.aheadMB || 0;
  }
  try { lib.unlink_sync("in"); } catch (e) { /* ignore */ }
  await lib.mkblockreaderdev("in", live ? LIVE_SIZE : msg.size);
  if (live) {
    await openLive();
  } else {
    var opts = lib.av_dict_set_js_sync(0, "probesize", "2500000", 0);
    opts = lib.av_dict_set_js_sync(opts, "analyzeduration", "3000000", 0);
    fmt = await lib.avformat_open_input_js("in", 0, opts);
    if (!fmt) throw new Error("open failed");
    var r = await lib.avformat_find_stream_info(fmt, 0);
    if (r < 0) throw new Error("stream info failed");
  }
  inPkt = lib.av_packet_alloc_sync();

  var n = lib.AVFormatContext_nb_streams_sync(fmt);
  var streams = [];
  for (var i = 0; i < n; i++) {
    var st = lib.AVFormatContext_streams_a_sync(fmt, i);
    var par = lib.AVStream_codecpar_sync(st);
    var type = lib.AVCodecParameters_codec_type_sync(par);
    var id = lib.AVCodecParameters_codec_id_sync(par);
    var name = codecName(id);
    var exSize = lib.AVCodecParameters_extradata_size_sync(par);
    var exPtr = lib.AVCodecParameters_extradata_sync(par);
    var extradata = exSize > 0 && exPtr ? lib.copyout_u8_sync(exPtr, Math.min(exSize, 512)) : null;
    var profile = lib.AVCodecParameters_profile_sync(par);
    var level = lib.AVCodecParameters_level_sync(par);
    var s = {
      index: i,
      st: st,
      par: par,
      type: type === 0 ? "video" : type === 1 ? "audio" : type === 3 ? "subtitle" : "other",
      codec: name,
      codecId: id,
      tbNum: lib.AVStream_time_base_num_sync(st),
      tbDen: lib.AVStream_time_base_den_sync(st),
      profile: profile,
      level: level,
      width: lib.AVCodecParameters_width_sync(par),
      height: lib.AVCodecParameters_height_sync(par),
      channels: lib.AVCodecParameters_ch_layout_nb_channels_sync(par),
      sampleRate: lib.AVCodecParameters_sample_rate_sync(par),
      language: lib.shasha_meta_sync(fmt, i, "language") || "",
      title: lib.shasha_meta_sync(fmt, i, "title") || "",
      isDefault: (lib.shasha_disposition_sync(fmt, i) & 1) === 1,
      forced: (lib.shasha_disposition_sync(fmt, i) & 0x40) !== 0,
      attached: (lib.shasha_disposition_sync(fmt, i) & 0x400) !== 0, // صورة الغلاف
      delay: lib.shasha_video_delay_sync(par),
      fps: 0,
    };
    if (s.type === "video") {
      var fn = lib.AVStream_avg_frame_rate_num_sync(st), fd = lib.AVStream_avg_frame_rate_den_sync(st);
      if (!(fn > 0 && fd > 0)) {
        fn = lib.AVStream_r_frame_rate_num_sync(st);
        fd = lib.AVStream_r_frame_rate_den_sync(st);
      }
      s.fps = fn > 0 && fd > 0 ? fn / fd : 24;
    }
    if (s.type === "video") s.codecString = videoCodecString(name, extradata, profile, level);
    if (s.type === "video" && name === "hevc") s.tenBit = profile === 2 || (extradata && extradata.length > 1 && (extradata[1] & 31) === 2);
    streams.push(s);
  }
  var chapters = [];
  var nc = lib.shasha_nb_chapters_sync(fmt);
  for (var c = 0; c < nc; c++) {
    chapters.push({
      start: lib.shasha_chapter_time_sync(fmt, c, 0),
      end: lib.shasha_chapter_time_sync(fmt, c, 1),
      title: lib.shasha_chapter_title_sync(fmt, c) || "",
    });
  }
  var video = null;
  for (var v = 0; v < streams.length; v++) {
    if (streams[v].type === "video" && !streams[v].attached && (streams[v].codec === "h264" || streams[v].codec === "hevc")) {
      video = streams[v];
      break;
    }
  }
  media = {
    streams: streams,
    video: video,
    audio: streams.filter(function (x) { return x.type === "audio"; }),
    subs: streams.filter(function (x) { return x.type === "subtitle" && TEXT_SUBS[x.codec]; }),
    container: lib.shasha_fmt_name_sync(fmt) || "",
    // البث ما له مدة (المحرك يحسبها من "الحجم" الوهمي فتطلع خيالية)
    duration: live ? 0 : lib.shasha_fmt_duration_sync(fmt),
    startTime: lib.shasha_fmt_start_sync(fmt),
    chapters: chapters,
    live: live,
  };
  media.noDts = /matroska|webm/.test(media.container);
  var plain = function (x) {
    return {
      index: x.index, type: x.type, codec: x.codec, codecString: x.codecString, profile: x.profile, level: x.level,
      width: x.width, height: x.height, channels: x.channels, sampleRate: x.sampleRate, language: x.language,
      title: x.title, isDefault: x.isDefault, forced: x.forced, tenBit: !!x.tenBit,
    };
  };
  return {
    container: media.container,
    duration: media.duration,
    startTime: media.startTime,
    chapters: chapters,
    video: video ? plain(video) : null,
    audio: media.audio.map(plain),
    subs: media.subs.map(plain),
  };
}

/* ───── الناتج (MP4 مجزّأ) ───── */
// movenc يكتب حجم الصندوق (moof) صفر وبعدين يرجع يصححه. لو حد المخزن طاح في نص الصندوق، التصحيح يجينا
// كتابة لمكان قبل (مو بالترتيب). كنا نلصقه بالآخر، فيطلع moof حجمه صفر والمشغّل يقول "ما قدر يفك"
// (وهذا اللي كان يوقّف الصورة ويعيد المقطع بعد التقديم/الترجيع). الحين نكتب كل شي بمكانه، وما نرسل إلا صناديق كاملة.
function Out() {
  this.buf = new Uint8Array(1 << 20);
  this.base = 0; // مكان أول بايت في buf من بداية الناتج
  this.size = 0; // كم بايت عندنا ما انرسلت
}
Out.prototype.write = function (pos, data) {
  var off = pos - this.base;
  if (off < 0) {
    // تصحيح لشي انرسل خلاص (ما يصير لأننا نرسل صناديق كاملة بس)
    log("late write", pos, this.base);
    return;
  }
  var end = off + data.length;
  if (end > this.buf.length) {
    var nb = new Uint8Array(Math.max(end, this.buf.length * 2));
    nb.set(this.buf.subarray(0, this.size));
    this.buf = nb;
  }
  this.buf.set(data, off);
  if (end > this.size) this.size = end;
};
/** الصناديق الكاملة من أول المخزن (moof حجمه صفر = لسا ما تصحح، ننتظره) */
Out.prototype.ready = function () {
  var b = this.buf;
  var o = 0;
  while (o + 8 <= this.size) {
    var size = ((b[o] << 24) >>> 0) + (b[o + 1] << 16) + (b[o + 2] << 8) + b[o + 3];
    var hdr = 8;
    if (size === 1) {
      if (o + 16 > this.size) break;
      size = (((b[o + 8] << 24) >>> 0) + (b[o + 9] << 16) + (b[o + 10] << 8) + b[o + 11]) * 4294967296 +
        ((b[o + 12] << 24) >>> 0) + (b[o + 13] << 16) + (b[o + 14] << 8) + b[o + 15];
      hdr = 16;
    }
    if (size < hdr || o + size > this.size) break;
    o += size;
  }
  return o;
};
Out.prototype.take = function () {
  var n = this.ready();
  if (!n) return null;
  var out = this.buf.slice(0, n);
  this.buf.copyWithin(0, n, this.size);
  this.size -= n;
  this.base += n;
  return out;
};

/* ───── تحليل الكلام (للمزامنة) ─────
 * نفلتر الصوت لنطاق الكلام (300–3400Hz) ونحسب الطاقة لكل 50ms */
function Speech(rate, pcmSrc) {
  this.rate = rate;
  this.win = Math.round(rate * DT);
  // مرشّحين biquad: تمرير عالي 300Hz وتمرير منخفض 3400Hz
  this.hp = biquad("hp", 300, rate);
  this.lp = biquad("lp", 3400, rate);
  this.idx = -1;
  this.acc = 0;
  this.n = 0;
  this.out = [];
  this.first = -1;
  this.setPcm(pcmSrc || null);
}

/* ───── الصوت نفسه بـ 16kHz (لكاشف الكلام الذكي وللترجمة بالذكاء الاصطناعي) ─────
 * نخلط القناتين، نفلتر فوق 7kHz (مرشّحين)، وناخذ عيّنة من كل ٣ (48k → 16k). نرسلها كل نص ثانية مع وقت أول عيّنة */
var PCM_RATE = 16000;
Speech.prototype.setPcm = function (src) {
  if (this.pcmSrc && this.pcmFill) this.sendPcm();
  this.pcmSrc = src;
  this.pcmBuf = src ? new Float32Array(8000) : null;
  this.pcmFill = 0;
  this.pcmAt = 0;
  this.d1 = biquad("lp", 7000, this.rate);
  this.d2 = biquad("lp", 7000, this.rate);
};
Speech.prototype.sendPcm = function () {
  if (!this.pcmSrc || !this.pcmFill) return;
  var v = this.pcmBuf.slice(0, this.pcmFill);
  post({ t: "pcm", src: this.pcmSrc, at: this.pcmAt, v: v }, [v.buffer]);
  this.pcmFill = 0;
};
Speech.prototype.pushPcm = function (pos, L, R, count) {
  var d1 = this.d1, d2 = this.d2, buf = this.pcmBuf;
  var step = this.rate / PCM_RATE;
  for (var i = 0; i < count; i++) {
    var y = run(d2, run(d1, (L[i] + R[i]) * 0.5));
    var n = pos + i;
    if (n % step !== 0) continue;
    if (!this.pcmFill) this.pcmAt = n / this.rate;
    buf[this.pcmFill++] = y;
    if (this.pcmFill === buf.length) this.sendPcm();
  }
};
function biquad(kind, f, rate) {
  var w = (2 * Math.PI * f) / rate;
  var cos = Math.cos(w);
  var alpha = Math.sin(w) / (2 * Math.SQRT1_2);
  var b0, b1, b2;
  if (kind === "lp") {
    b0 = (1 - cos) / 2; b1 = 1 - cos; b2 = (1 - cos) / 2;
  } else {
    b0 = (1 + cos) / 2; b1 = -(1 + cos); b2 = (1 + cos) / 2;
  }
  var a0 = 1 + alpha;
  return { b0: b0 / a0, b1: b1 / a0, b2: b2 / a0, a1: (-2 * cos) / a0, a2: (1 - alpha) / a0, x1: 0, x2: 0, y1: 0, y2: 0 };
}
function run(f, x) {
  var y = f.b0 * x + f.b1 * f.x1 + f.b2 * f.x2 - f.a1 * f.y1 - f.a2 * f.y2;
  f.x2 = f.x1; f.x1 = x; f.y2 = f.y1; f.y1 = y;
  return y;
}
Speech.prototype.push = function (startSec, planes, count) {
  var L = planes[0];
  var R = planes.length > 1 ? planes[1] : planes[0];
  // نمشي بعدّاد عيّنات متصل (أوقات الإطارات متذبذبة شوي)، ونرجع لوقت الإطار بس لو فيه فجوة حقيقية
  var startSample = Math.round(startSec * this.rate);
  if (this.next === undefined || this.next === null || Math.abs(startSample - this.next) > this.rate * 0.15) {
    // قفزة (تقديم أو فجوة): اللي قبلها يطلع لحاله، والمرشّحات تبدأ من جديد
    if (this.pcmSrc) {
      this.sendPcm();
      this.d1 = biquad("lp", 7000, this.rate);
      this.d2 = biquad("lp", 7000, this.rate);
    }
    this.next = startSample;
  }
  var pos = this.next;
  this.next += count;
  if (this.pcmSrc) this.pushPcm(pos, L, R, count);
  var hp = this.hp, lp = this.lp;
  var hb0 = hp.b0, hb1 = hp.b1, hb2 = hp.b2, ha1 = hp.a1, ha2 = hp.a2;
  var lb0 = lp.b0, lb1 = lp.b1, lb2 = lp.b2, la1 = lp.a1, la2 = lp.a2;
  var hx1 = hp.x1, hx2 = hp.x2, hy1 = hp.y1, hy2 = hp.y2;
  var lx1 = lp.x1, lx2 = lp.x2, ly1 = lp.y1, ly2 = lp.y2;
  var win = this.win;
  var i = 0;
  while (i < count) {
    var idx = Math.floor((pos + i) / win);
    if (idx !== this.idx) {
      this.flush();
      this.idx = idx;
    }
    // كم عيّنة باقية في نفس الجزء الزمني
    var stop = Math.min(count, (idx + 1) * win - pos);
    var acc = 0;
    var from = i;
    for (; i < stop; i++) {
      var x = (L[i] + R[i]) * 0.5;
      var y = hb0 * x + hb1 * hx1 + hb2 * hx2 - ha1 * hy1 - ha2 * hy2;
      hx2 = hx1; hx1 = x; hy2 = hy1; hy1 = y;
      var z = lb0 * y + lb1 * lx1 + lb2 * lx2 - la1 * ly1 - la2 * ly2;
      lx2 = lx1; lx1 = y; ly2 = ly1; ly1 = z;
      acc += z * z;
    }
    this.acc += acc;
    this.n += i - from;
  }
  hp.x1 = hx1; hp.x2 = hx2; hp.y1 = hy1; hp.y2 = hy2;
  lp.x1 = lx1; lp.x2 = lx2; lp.y1 = ly1; lp.y2 = ly2;
};
Speech.prototype.flush = function () {
  if (this.idx >= 0 && this.n > this.win * 0.5) {
    if (this.first < 0 || this.idx !== this.first + this.out.length) {
      this.send();
      this.first = this.idx;
    }
    this.out.push(10 * Math.log10(this.acc / this.n + 1e-12));
  }
  this.acc = 0;
  this.n = 0;
};
Speech.prototype.send = function () {
  this.sendPcm();
  if (this.out.length) {
    var v = new Float32Array(this.out);
    post({ t: "speech", i0: this.first, v: v }, [v.buffer]);
  }
  this.out = [];
  this.first = -1;
};

/* ───── نسمع الصوت قدّام (للمزامنة التلقائية) ─────
 * التشغيل يحلل الكلام بس للجزء اللي يجهّزه (٤٥ ثانية قدّام في الجوال)، فالمزامنة تحتاج دقايق.
 * هنا نفتح الملف مرة ثانية باتصال ثاني ونقرا الصوت بس من أبعد مكان سمعناه، ونحلل كلامه.
 * المكتبة ما تتحمل أمرين بنفس الوقت، فالسماع يمشي خطوات صغيرة من داخل حلقة التشغيل نفسها،
 * بس لما التشغيل جاهز قدّام ٢٥ ثانية على الأقل، وكل خطوة قراءتها قليلة ومهلتها قصيرة.
 * ولو صار أي خطأ نوقفه بهدوء: التشغيل أهم. */
var scan = null; // {at, until, fmt, pkt, chain, speech, ss, reached, done, stop}
var scanSrc = null;
var scanTrash = [];

function scanRequest(on, at, span) {
  if (scan) scanTrash.push(scan);
  scan = null;
  if (on && media && at >= 0) scan = { at: at, until: at + (span > 0 ? Math.min(span, 600) : 240), reached: at };
}

function scanFree(sc) {
  sc.done = true;
  try {
    if (sc.speech) { sc.speech.flush(); sc.speech.send(); }
    freeAudioChain(sc.chain);
    if (sc.pkt) lib.av_packet_free_js_sync(sc.pkt);
    if (sc.fmt) lib.avformat_close_input_js_sync(sc.fmt);
  } catch (e) { /* ignore */ }
  sc.chain = null;
  sc.pkt = 0;
  sc.fmt = 0;
  if (sc.src) {
    sc.src.close();
    if (scanSrc === sc.src) scanSrc = null;
  }
}

/** خطوة وحدة. يرجّع true لو سوّى شي (عشان الحلقة تكمل بدون انتظار) */
async function scanStep(ss) {
  while (scanTrash.length) scanFree(scanTrash.shift());
  var sc = scan;
  var a = ss.audio;
  if (!sc || sc.done || !a || !src) return false;
  // التشغيل نفسه (مو "أذن" بس) والنت بالكاد يلحق على الملف (4K مثلًا): ما نسمع قدّام، التشغيل أهم.
  // المزامنة والذكاء الاصطناعي ياخذون الصوت من التشغيل نفسه (أبطأ شوي بس بدون تقطيع)
  if (session && !netRoomy()) return false;
  // ملف منزّل في الجوال/الآيباد: القراءة من الجهاز سريعة جدًا، فالسماع قدّام كان يقرا مئات الميقا بالثانية
  // (تقرير الآيباد: now300+) وهو يشغّل 4K. نهدّيه لـ ٨ ميقا/ث عشان ما يزاحم التشغيل على المعالج والذاكرة
  if (lowMemory && sc.src && sc.src.blob) {
    var nowT = Date.now();
    if (!sc.pace || nowT - sc.pace.t > 6000) sc.pace = { t: nowT, b: sc.src.readBytes || 0 };
    var dt = (nowT - sc.pace.t) / 1000;
    if (dt > 0.3 && ((sc.src.readBytes || 0) - sc.pace.b) / dt > 8e6) return false;
  }
  try {
    if (!sc.fmt) {
      sc.src = src.blob ? new BlobSource(src.blob) : new Source(src.url, src.size, src.headers);
      sc.src.timeout = 8000;
      sc.src.retries = 1;
      scanSrc = sc.src;
      try { lib.unlink_sync("scan"); } catch (e) { /* ignore */ }
      await lib.mkblockreaderdev("scan", src.size);
      sc.fmt = await lib.avformat_open_input_js("scan", 0, 0);
      if (!sc.fmt) throw new Error("scan open");
      var n = lib.AVFormatContext_nb_streams_sync(sc.fmt);
      // الصوت + الترجمات النصية (الترجمة اللي داخل الملف مرجع للمزامنة، وحجمها ما يذكر)
      for (var i = 0; i < n; i++) {
        var st = media.streams[i];
        var keep = i === a.index || (st && st.type === "subtitle" && TEXT_SUBS[st.codec]);
        lib.AVStream_discard_s_sync(lib.AVFormatContext_streams_a_sync(sc.fmt, i), keep ? 0 : AVDISCARD_ALL);
      }
      var t = split64(Math.floor((sc.at + media.startTime) * 1e6));
      await lib.avformat_seek_file_max(sc.fmt, -1, t[0], t[1], 0);
      sc.pkt = lib.av_packet_alloc_sync();
      sc.chain = await makeAudioChain(a, { channels: 2, encode: null });
      sc.speech = new Speech(48000, wantPcm ? "scan" : null);
      sc.ss = { chain: sc.chain, audio: a, speech: sc.speech };
      sc.lastPost = Date.now();
      return true;
    }
    // ٦٤KB صوت بالكثير في الخطوة (ثانية أو ثانيتين)
    var res = await lib.ff_read_frame_multi(sc.fmt, sc.pkt, { limit: 64 * 1024, unify: true });
    if (sc !== scan) return true;
    var code = res[0];
    var pkts = res[1][0] || [];
    var q = [];
    var cues = [];
    for (var k = 0; k < pkts.length; k++) {
      var p = pkts[k];
      if (p.stream_index !== a.index) {
        var ts = media.streams[p.stream_index];
        var sp = i64(p.pts, p.ptshi);
        if (ts && ts.type === "subtitle" && sp !== null) {
          var sstart = tsSec(sp, ts) - media.startTime;
          var sdur = i64(p.duration, p.durationhi);
          cues.push({ stream: ts.index, start: sstart, end: sstart + (sdur ? (sdur * ts.tbNum) / ts.tbDen : 3), text: subText(ts.codec, p.data) });
        }
        continue;
      }
      q.push(p);
      var pts = i64(p.pts, p.ptshi);
      if (pts !== null) sc.reached = tsSec(pts, a) - media.startTime;
    }
    if (cues.length) post({ t: "subs", cues: cues, scan: true });
    var eof = code === lib.AVERROR_EOF;
    if (q.length || eof) await audioFrames(sc.ss, q, eof);
    if (Date.now() - sc.lastPost > 1000) {
      sc.speech.send();
      sc.lastPost = Date.now();
    }
    if (eof || sc.reached >= sc.until) {
      scanFree(sc);
      return true;
    }
    if (code < 0 && code !== -lib.EAGAIN && code !== -6) throw new Error("scan read " + code);
    return true;
  } catch (e) {
    log("scan stopped", String(e));
    scanFree(sc);
    return false;
  }
}

/* ───── يسمع بس (بدون تشغيل) ─────
 * الجوال لما يشغّل الملف بنفسه (MP4 مثلًا) ما نقدر نقرا صوته بسرعة، فنفتح المحرك "أذن" بس: ما يشغّل
 * شي، يسمع قدّام مكان التشغيل (نفس السماع قدّام) عشان المزامنة والذكاء الاصطناعي. */
var listenAudio = null;
var listening = false;
async function listenLoop() {
  if (listening) return;
  listening = true;
  try {
    while (listenAudio && !session) {
      var did = false;
      if (scan || scanTrash.length) did = await scanStep({ audio: listenAudio });
      await sleep(did ? 0 : 300);
    }
  } finally {
    listening = false;
  }
}

/* ───── التشغيل ───── */

function tsSec(v, s) {
  return v === null ? null : (v * s.tbNum) / s.tbDen;
}

/** محوّل الصوت: يفك أي صوت ويرجّعه 48kHz (stereo أو 5.1) ويحوّله AAC لو مطلوب */
async function makeAudioChain(s, opt) {
  var ch = {};
  var codec = lib.avcodec_find_decoder_sync(s.codecId);
  if (!codec) throw new Error("no decoder for " + s.codec);
  var c = lib.avcodec_alloc_context3_sync(codec);
  lib.avcodec_parameters_to_context_sync(c, s.par);
  lib.shasha_set_pkt_timebase_sync(c, s.tbNum, s.tbDen);
  // نخفف الحمل: DTS-HD نفك الطبقة الأساسية بس، و TrueHD/AC3 ننزلها لعدد القنوات اللي نحتاجه
  if (s.codec === "dts") lib.av_opt_set_sync(c, "core_only", "1", 1);
  if (opt.channels === 2 && (s.codec === "truehd" || s.codec === "mlp" || s.codec === "ac3" || s.codec === "eac3"))
    lib.av_opt_set_sync(c, "downmix", "stereo", 1);
  // TrueHD 7.1/Atmos: نفك طبقة 5.1 بس (أخف بكثير)
  if (opt.channels === 6 && (s.codec === "truehd" || s.codec === "mlp")) lib.av_opt_set_sync(c, "downmix", "5.1(side)", 1);
  if (lib.avcodec_open2_sync(c, codec, 0) < 0) throw new Error("decoder open failed");
  ch.dec = c;
  ch.decPkt = lib.av_packet_alloc_sync();
  ch.decFrame = lib.av_frame_alloc_sync();
  ch.channels = opt.channels;
  ch.encode = opt.encode; // "aac" | "ac3" | null
  // AC3 (للتلفزيون) أسرع بكثير من AAC ويحافظ على 5.1 للسماعات
  ch.layout = opt.channels === 6 ? (opt.encode === "ac3" ? 0x60f : 0x3f) : 3;
  if (opt.encode) {
    var isAc3 = opt.encode === "ac3";
    var enc = await lib.ff_init_encoder(isAc3 ? "ac3" : "aac", {
      ctx: {
        bit_rate: isAc3 ? (opt.channels === 6 ? 640000 : 224000) : opt.channels === 6 ? 384000 : 192000,
        sample_fmt: AV_SAMPLE_FMT_FLTP,
        sample_rate: 48000,
        channel_layout: ch.layout,
        channels: opt.channels,
      },
      time_base: [1, 48000],
      options: isAc3 ? {} : { aac_coder: "fast" },
    });
    ch.enc = enc[1];
    ch.encFrame = enc[2];
    ch.encPkt = enc[3];
    ch.frameSize = enc[4] || 1024;
    ch.par = lib.avcodec_parameters_alloc_sync();
    lib.avcodec_parameters_from_context_sync(ch.par, ch.enc);
  }
  return ch;
}

async function initFilter(ch, frame, s) {
  var inLayout = frame.channel_layout || (frame.channels === 1 ? 4 : frame.channels === 2 ? 3 : 0);
  var g = await lib.ff_init_filter_graph(
    "aresample",
    {
      sample_rate: frame.sample_rate,
      sample_fmt: frame.format,
      channel_layout: inLayout,
      channels: frame.channels,
      time_base: [s.tbNum, s.tbDen],
    },
    {
      sample_rate: 48000,
      sample_fmt: AV_SAMPLE_FMT_FLTP,
      channel_layout: ch.layout,
      channels: ch.channels,
      frame_size: ch.encode ? ch.frameSize : 0,
      time_base: [1, 48000],
    }
  );
  ch.graph = g[0];
  ch.fsrc = g[1];
  ch.fsink = g[2];
  ch.inKey = frame.sample_rate + "/" + frame.format + "/" + inLayout + "/" + frame.channels;
}

function freeAudioChain(ch) {
  if (!ch) return;
  try {
    if (ch.graph) lib.avfilter_graph_free_js_sync(ch.graph);
    lib.ff_free_decoder_sync(ch.dec, ch.decPkt, ch.decFrame);
    if (ch.enc) lib.ff_free_encoder_sync(ch.enc, ch.encFrame, ch.encPkt);
    if (ch.par) lib.avcodec_parameters_free_js_sync(ch.par);
  } catch (e) { /* ignore */ }
}

/** يفك الصوت ويرجّع الإطارات (48kHz) + يحلل الكلام */
async function audioFrames(ss, packets, fin) {
  var ch = ss.chain;
  var frames = await lib.ff_decode_multi(ch.dec, ch.decPkt, ch.decFrame, packets, { fin: fin, ignoreErrors: true });
  if (!frames.length && !fin) return [];
  if (!ch.graph && frames.length) await initFilter(ch, frames[0], ss.audio);
  if (!ch.graph) return [];
  var out = await lib.ff_filter_multi(ch.fsrc, ch.fsink, ch.decFrame, frames, { fin: fin });
  if (ss.speech) {
    for (var i = 0; i < out.length; i++) {
      var f = out[i];
      var p = i64(f.pts, f.ptshi);
      if (p === null) continue;
      ss.speech.push(p / 48000 - media.startTime, f.data, f.nb_samples);
    }
  }
  return out;
}

function Session(msg) {
  this.sid = msg.sid;
  this.at = msg.at || 0;
  this.cancel = false;
  this.audio = msg.audio >= 0 ? media.streams[msg.audio] : null;
  this.audioMode = msg.audioMode; // "copy" | "aac" | "ac3" | "none"
  this.channels = msg.channels || 2;
  this.hevcTag = !!msg.hevcTag;
  this.subs = msg.subs !== false;
  this.ahead = msg.ahead > 0 ? msg.ahead : AHEAD;
  this.out = null;
  this.chain = null;
  this.speech = null;
  this.lastOut = 0; // آخر وقت (ثواني) طلع في الناتج
  this.lastVideoDts = null;
  this.aNext = null; // وقت إطار الصوت الجاي (بوحدة الناتج)
  // الصوت يبدأ من هنا (ثواني، بعد التقديم): اللي قبله ما بينسمع
  this.audioFrom = this.at > 1 ? this.at - 0.5 : null;
}

function setDiscard(ss) {
  for (var i = 0; i < media.streams.length; i++) {
    var s = media.streams[i];
    var keep = s === media.video || s === ss.audio || (ss.subs && s.type === "subtitle" && TEXT_SUBS[s.codec]);
    lib.AVStream_discard_s_sync(s.st, keep ? 0 : AVDISCARD_ALL);
  }
}

async function startMuxer(ss) {
  ss.out = new Out();
  try { lib.unlink_sync("out.mp4"); } catch (e) { /* ignore */ }
  await lib.mkwriterdev("out.mp4");
  var tracks = [];
  if (media.video) tracks.push([media.video.par, media.video.tbNum, media.video.tbDen]);
  if (ss.audio && ss.audioMode === "copy") tracks.push([ss.audio.par, ss.audio.tbNum, ss.audio.tbDen]);
  if (ss.audio && (ss.audioMode === "aac" || ss.audioMode === "ac3")) tracks.push([ss.chain.par, 1, 48000]);
  var m = lib.ff_init_muxer_sync({ format_name: "mp4", filename: "out.mp4", open: true, codecpars: true }, tracks);
  ss.oc = m[0];
  ss.pb = m[2];
  ss.ost = m[3];
  ss.vOut = media.video ? 0 : -1;
  ss.aOut = ss.audio && ss.audioMode !== "none" ? (media.video ? 1 : 0) : -1;
  if (media.video && media.video.codec === "hevc" && ss.hevcTag) {
    // MKTAG('h','v','c','1') عشان Safari والتلفزيونات
    lib.AVCodecParameters_codec_tag_s_sync(lib.AVStream_codecpar_sync(ss.ost[0]), 0x31637668);
  }
  // AC3/E-AC3 المنسوخ يحتاج معلومات من أول حزمة قبل رأس الملف (delay_moov)
  var flags = "frag_keyframe+empty_moov+default_base_moof+frag_discont";
  if (ss.audio && ((ss.audioMode === "copy" && (ss.audio.codec === "ac3" || ss.audio.codec === "eac3")) || ss.audioMode === "ac3")) flags += "+delay_moov";
  var d = lib.av_dict_set_js_sync(0, "movflags", flags, 0);
  d = lib.av_dict_set_js_sync(d, "frag_duration", "1000000", 0);
  d = lib.av_dict_set_js_sync(d, "avoid_negative_ts", "disabled", 0);
  // بدون هذا movenc يبدأ وقت فك الصورة من وقت عرض أول إطار، فكل الصورة تتأخر عن الصوت بعدد إطارات B
  // (٣ إطارات = ١٢٥ms في ٢٤ إطار)، ويحسب إن قائمة التعديل (elst) بتصلحها، والمشغّلات ما تقراها في الأجزاء
  d = lib.av_dict_set_js_sync(d, "use_editlist", "0", 0);
  // avformat_write_header تبي مؤشر لمؤشر القاموس
  var dp = lib.ff_malloc_int32_list_sync([d]);
  var r = lib.avformat_write_header_sync(ss.oc, dp);
  lib.free_sync(dp);
  if (r < 0) throw new Error("write header failed: " + lib.ff_error_sync(r));
  ss.tbOut = ss.ost.map(function (st) {
    return [lib.AVStream_time_base_num_sync(st), lib.AVStream_time_base_den_sync(st)];
  });
  lib.avio_flush_sync(ss.pb);
  var init = ss.out.take();
  if (init) post({ t: "media", sid: ss.sid, data: init, end: 0 }, [init.buffer]);
}

function writePacket(ss, outIndex, data, pts, dts, dur, flags, tbNum, tbDen) {
  if (media.shift) {
    var sh = Math.round((media.shift * tbDen) / tbNum);
    if (pts !== null) pts -= sh;
    if (dts !== null) dts -= sh;
  }
  var to = ss.tbOut[outIndex];
  var k = (tbNum * to[1]) / (tbDen * to[0]);
  var p = pts === null ? null : Math.round(pts * k);
  var d = dts === null ? p : Math.round(dts * k);
  var du = Math.round((dur || 0) * k);
  var pp = p === null ? [0, NOPTS_HI] : split64(p);
  var dd = d === null ? [0, NOPTS_HI] : split64(d);
  var uu = split64(du);
  lib.ff_copyin_packet_sync(inPkt, {
    data: data, pts: pp[0], ptshi: pp[1], dts: dd[0], dtshi: dd[1],
    duration: uu[0], durationhi: uu[1], stream_index: outIndex, flags: flags,
  });
  var r = lib.av_interleaved_write_frame_sync(ss.oc, inPkt);
  lib.av_packet_unref_sync(inPkt);
  if (r < 0) log("write error", outIndex, lib.ff_error_sync(r));
}

/**
 * الصوت: أوقات MKV بالملي ثانية فتجي متذبذبة (1008/1056 بدل 1024 عيّنة)، و Safari يرمي الأجزاء
 * اللي فيها تداخل. فنكتب أوقات متصلة بالضبط (كل إطار يبدأ لما يخلص اللي قبله)،
 * ونرجع لوقت الملف بس لو فيه فجوة حقيقية (أكثر من 150ms).
 */
function writeAudio(ss, data, pts, dur, flags, tbNum, tbDen) {
  if (media.shift && pts !== null) pts -= Math.round((media.shift * tbDen) / tbNum);
  var to = ss.tbOut[ss.aOut];
  var k = (tbNum * to[1]) / (tbDen * to[0]);
  var p = pts === null ? null : Math.round(pts * k);
  var d = Math.round((dur || 0) * k);
  var perSec = to[1] / to[0];
  // وحدة الوقت = عيّنة: نقرّب المدة لأقرب 256 (AAC = 1024، AC3 = 1536)
  if (to[0] === 1 && d > 0) d = Math.max(256, Math.round(d / 256) * 256);
  var exp = ss.aNext;
  if (p !== null && (exp === null || Math.abs(p - exp) > perSec * 0.15)) exp = p;
  if (exp === null) return;
  ss.aNext = exp + (d > 0 ? d : 0);
  // إطار التهيئة في AAC يجي قبل الصفر: ما نحتاجه
  if (exp < 0) return;
  var pp = split64(exp);
  var uu = split64(d);
  lib.ff_copyin_packet_sync(inPkt, {
    data: data, pts: pp[0], ptshi: pp[1], dts: pp[0], dtshi: pp[1],
    duration: uu[0], durationhi: uu[1], stream_index: ss.aOut, flags: flags,
  });
  var r = lib.av_interleaved_write_frame_sync(ss.oc, inPkt);
  lib.av_packet_unref_sync(inPkt);
  if (r < 0) log("audio write error", lib.ff_error_sync(r));
}

/**
 * الفيديو في MKV ما فيه DTS (وقت الفك): نحسبه من ترتيب الـ PTS (نفس فكرة FFmpeg).
 * نبدأ النافذة بقيم وهمية قبل أول إطار عشان الأوقات تطلع منتظمة من البداية.
 */
function videoDts(ss, pts) {
  var delay = ss.reorder;
  if (!ss.ptsBuf) {
    ss.ptsBuf = [];
    for (var i = delay; i >= 1; i--) ss.ptsBuf.push(pts - i * ss.frameDur);
  }
  var buf = ss.ptsBuf;
  buf.push(pts);
  buf.sort(function (a, b) { return a - b; });
  if (buf.length > delay + 1) buf.shift();
  var d = buf[0];
  if (d > pts) d = pts;
  if (ss.lastVideoDts !== null && d <= ss.lastVideoDts) d = ss.lastVideoDts + 1;
  ss.lastVideoDts = d;
  return d;
}

function sendSubs(ss, list) {
  if (!list.length) return;
  post({ t: "subs", sid: ss.sid, cues: list });
}

function subText(codec, bytes) {
  var text = new TextDecoder("utf-8").decode(bytes);
  if (codec === "ass" || codec === "ssa") {
    // ReadOrder,Layer,Style,Name,MarginL,MarginR,MarginV,Effect,Text
    var parts = text.split(",");
    if (parts.length >= 9) text = parts.slice(8).join(",");
  }
  return text;
}

async function runSession(ss) {
  var v = media.video;
  var a = ss.audio;
  // نقطة البداية: أقرب نقطة مفتاحية قبل المكان المطلوب
  var target = Math.max(0, ss.at + media.startTime);
  // البث المباشر ما فيه تقديم: نكمل من وين ما وصلنا
  // نبدأ من نص الملف/البث: أول صورة لازم تكون كاملة (شوف ss.vFloor تحت)
  ss.midStart = media.live || ss.at > 0.5 || !!session.readAny;
  if (!media.live && (ss.at > 0.5 || session.readAny)) {
    // قريب من البداية: نسمح لحد ثانية بعد المكان، لأن أول نقطة مفتاحية غالبًا بعد الصفر بأجزاء من الثانية،
    // والبحث عن "قبل الصفر" كان يطيّحنا على النقطة الثانية (بعد ٤-١٠ ثواني) ويعلّق التشغيل على 0:00
    var us = Math.floor((ss.at < 1 ? target + 1 : target) * 1e6);
    var t = split64(us);
    var r = await lib.avformat_seek_file_max(fmt, -1, t[0], t[1], 0);
    if (r < 0) {
      t = split64(0);
      await lib.avformat_seek_file_max(fmt, -1, t[0], t[1], 0);
    }
  }
  setDiscard(ss);
  // AAC داخل TS (البث خصوصًا) يجي بترويسة ADTS ومعلوماته مو في رأس الملف، و MP4 يبيها في الرأس (وإلا
  // "Malformed AAC" والمشغّل يرفض). فنفكه ونرجع نحوّله AAC (خفيف، أسرع من التشغيل بعشرين مرة)
  if (a && a.codec === "aac" && ss.audioMode === "copy" && /mpegts/.test(media.container)) {
    ss.audioMode = "aac";
    // (المحوّل يطلع ستيريو أو 5.1 بس؛ الجوال ستيريو دايم)
    ss.channels = ss.channels === 6 && !lowMemory ? 6 : 2;
  }
  var encoding = ss.audioMode === "aac" || ss.audioMode === "ac3";
  if (a && (encoding || wantSpeech)) {
    ss.chain = await makeAudioChain(a, { channels: ss.channels, encode: ss.audioMode === "aac" || ss.audioMode === "ac3" ? ss.audioMode : null });
    if (wantSpeech) ss.speech = new Speech(48000, wantPcm ? "play" : null);
  }
  await startMuxer(ss);
  if (v) {
    // نافذة ترتيب الصور لحساب وقت الفك: HEVC (x265 بإطارات B كثيرة وهرمية) يحتاج أوسع، والأوسع ما يضر
    ss.reorder = Math.max(v.delay || 0, v.codec === "hevc" ? 6 : 4);
    ss.frameDur = Math.max(1, Math.round(v.tbDen / (v.tbNum * (v.fps || 24))));
  }

  var audioQueue = [];
  var lastPost = Date.now();
  for (;;) {
    // نفسح المجال للرسائل (تقديم/تأخير ومكان التشغيل): بدون هذا الحلقة ممكن تحجزها لين تخلص
    await sleep(0);
    if (ss.cancel) break;
    // ما نسبق التشغيل بأكثر من AHEAD ثانية (ووقت الانتظار نسمع الصوت اللي قدّام للمزامنة)
    while (!ss.cancel && ss.lastOut - playhead > ss.ahead) {
      if ((scan || scanTrash.length) && ss.lastOut - playhead > Math.min(25, ss.ahead - 5) && (await scanStep(ss))) {
        await sleep(0);
        continue;
      }
      await sleep(300);
    }
    if (ss.cancel) break;
    // الجوال: لو جاهز قدّام ١٢ ثانية، نجهّز الباقي بهدوء (٦ أضعاف سرعة التشغيل بالكثير) بدل دفعة وحدة،
    // عشان الذاكرة المؤقتة ما تتكدّس مرة وحدة (Safari يقفل الصفحة لو كبرت فجأة)
    if (lowMemory && ss.lastOut - playhead > 12) {
      if (ss.paceT == null) { ss.paceT = Date.now(); ss.paceM = ss.lastOut; }
      while (!ss.cancel && ss.lastOut - ss.paceM > ((Date.now() - ss.paceT) / 1000) * 6 + 2) await sleep(100);
      if (ss.cancel) break;
    } else {
      ss.paceT = null;
    }
    // أول القراءات صغيرة عشان الصورة تطلع بسرعة، بعدها دفعات أكبر
    ss.reads = (ss.reads || 0) + 1;
    var res = await lib.ff_read_frame_multi(fmt, inPkt, { limit: ss.reads < 4 ? 256 * 1024 : 768 * 1024, unify: true });
    if (ss.cancel) break;
    session.readAny = true;
    // بعد ما طلع أول جزء: نحفظ أول الملف وآخره (اللي قريناهم وقت الفتح والبحث) للمرة الجاية
    if (!ss.pcSaved && ss.lastOut > 0) {
      ss.pcSaved = true;
      pcSave();
    }
    var code = res[0];
    var pkts = res[1][0] || [];
    var cues = [];
    for (var i = 0; i < pkts.length; i++) {
      var p = pkts[i];
      var s = media.streams[p.stream_index];
      var pts = i64(p.pts, p.ptshi);
      var dts = i64(p.dts, p.dtshi);
      var dur = i64(p.duration, p.durationhi);
      // البث: دخلنا من نص المقطع، فالصورة لازم تبدأ من أول صورة كاملة (والصوت معها)، وإلا Safari ما يعرض شي
      if (media.live && v && !ss.gotKey) {
        if (s === v && p.flags & 1) {
          ss.gotKey = true;
          // أول صورة كاملة تصير بداية الوقت (0)، عشان التشغيل يبدأ على طول بدون فراغ قبلها
          // (مرة وحدة للبث كله: الجلسات اللي بعدها (تغيير الصوت) تكمل على نفس الوقت)
          if (media.shift == null) media.shift = Math.max(0, tsSec(pts === null ? dts : pts, s) - media.startTime);
        }
        else if (s === v || s === a) continue;
      }
      if (s === v) {
        if (pts === null) pts = dts;
        if (pts === null) continue;
        // بداية من النص (تكملة حلقة، تقديم، بث): نبدأ من أول صورة كاملة، والصور اللي بعدها وقتها قبلها
        // (صور "قيادية" في 4K المضغوط بـ x265: تعتمد على صور قبل نقطة البداية ما عندنا) نرميها.
        // كانت تطلع للآيباد صور ناقصة، و Safari يوقف الصورة والصوت يكمل
        // (HEVC بس: المواصفة تقول هالصور ما تعتمد عليها اللي بعدها، فرميها سليم. في H.264 ممكن يعتمد عليها غيرها)
        if (v.codec === "hevc") {
          if (ss.vFloor == null) {
            if (ss.midStart && !(p.flags & 1)) continue;
            ss.vFloor = pts;
          } else if (pts < ss.vFloor) {
            continue;
          }
        }
        // لو الملف ما فيه DTS نحسبه لكل الإطارات (ما نخلط بين المحسوب واللي من الملف)
        if (dts === null) media.noDts = true;
        if (media.noDts || (ss.lastVideoDts !== null && dts <= ss.lastVideoDts)) dts = videoDts(ss, pts);
        else ss.lastVideoDts = dts;
        // وقت الفك بعد وقت العرض = MP4 يرفض الإطار (يضيع وتخرب الصور اللي تعتمد عليه): نأخر العرض جزء من الثانية بداله
        if (dts > pts) pts = dts;
        writePacket(ss, ss.vOut, p.data, pts, dts, dur, p.flags, s.tbNum, s.tbDen);
        var sec = tsSec(pts, s) - media.startTime - (media.shift || 0);
        if (sec > ss.lastOut) ss.lastOut = sec;
      } else if (s === a) {
        // بعد التقديم: الصورة لازم تبدأ من النقطة المفتاحية (قبل المكان بثواني)، بس الصوت اللي قبل المكان
        // ما بينسمع، فما نضيّع وقت نحوّله (التشغيل يرجع أسرع)
        // (AC3 لازم أول حزمة منه قبل رأس الملف (delay_moov)، فالمنسوخ ننسخه عادي بس ما نفكه للمزامنة، والمحوّل AC3 ما نلمسه)
        var early = false;
        if (ss.audioFrom !== null) {
          var at0 = tsSec(pts === null ? dts : pts, s);
          if (at0 !== null && at0 - media.startTime < ss.audioFrom) early = true;
          else ss.audioFrom = null;
        }
        if (early && ss.audioMode === "aac") continue;
        // البث: صوت قبل أول صورة كاملة (يجي بعدها بالترتيب أحيانًا) ما نحتاجه، كان يطلع بوقت سالب
        if (media.live && media.shift != null) {
          var at1 = tsSec(pts === null ? dts : pts, s);
          if (at1 !== null && at1 - media.startTime < media.shift) continue;
        }
        if (ss.audioMode === "copy") {
          writeAudio(ss, p.data, pts === null ? dts : pts, dur, p.flags, s.tbNum, s.tbDen);
          if (!v) {
            var as = tsSec(pts, s) - media.startTime - (media.shift || 0);
            if (as > ss.lastOut) ss.lastOut = as;
          }
        }
        if (ss.chain && !(early && ss.audioMode === "copy")) audioQueue.push(p);
      } else if (s && s.type === "subtitle") {
        if (pts === null) continue;
        var start = tsSec(pts, s) - media.startTime;
        cues.push({ stream: s.index, start: start, end: start + (dur ? (dur * s.tbNum) / s.tbDen : 3), text: subText(s.codec, p.data) });
      }
    }
    if (ss.cancel) break;
    if (ss.chain && (audioQueue.length || code === lib.AVERROR_EOF)) {
      var eof = code === lib.AVERROR_EOF;
      var frames = await audioFrames(ss, audioQueue, eof);
      audioQueue = [];
      if (encoding && (frames.length || eof)) {
        var enc = await lib.ff_encode_multi(ss.chain.enc, ss.chain.encFrame, ss.chain.encPkt, frames, eof);
        for (var e = 0; e < enc.length; e++) {
          var ep = enc[e];
          var epts = i64(ep.pts, ep.ptshi);
          var edts = i64(ep.dts, ep.dtshi);
          writeAudio(ss, ep.data, epts === null ? edts : epts, i64(ep.duration, ep.durationhi), ep.flags, 1, 48000);
        }
      }
    }
    sendSubs(ss, cues);
    if (code === lib.AVERROR_EOF) {
      lib.av_write_trailer_sync(ss.oc);
      lib.avio_flush_sync(ss.pb);
      flushOut(ss, true);
      if (ss.speech) {
        ss.speech.flush();
        ss.speech.send();
      }
      post({ t: "eos", sid: ss.sid });
      break;
    }
    if (code < 0 && code !== -lib.EAGAIN) throw new Error("read failed: " + lib.ff_error_sync(code));
    lib.avio_flush_sync(ss.pb);
    flushOut(ss, false);
    if (ss.speech && Date.now() - lastPost > 1500) {
      ss.speech.send();
      lastPost = Date.now();
    }
  }
}

function flushOut(ss, force) {
  var buf = ss.out.size >= 64 * 1024 || force ? ss.out.take() : null;
  if (buf) post({ t: "media", sid: ss.sid, data: buf, end: ss.lastOut }, [buf.buffer]);
}

function closeSession(ss) {
  if (!ss) return;
  try {
    if (ss.oc) lib.ff_free_muxer_sync(ss.oc, ss.pb);
  } catch (e) { /* ignore */ }
  freeAudioChain(ss.chain);
  ss.oc = 0;
  ss.chain = null;
}

var running = null;

async function play(msg) {
  if (session) {
    session.cancel = true;
    var prev = running;
    if (prev) await prev.catch(function () {});
    closeSession(session);
  }
  var readAny = session ? session.readAny : false;
  var ss = new Session(msg);
  ss.readAny = readAny;
  session = ss;
  playhead = ss.at;
  running = runSession(ss).catch(function (e) {
    if (ss.cancel) return;
    post({ t: "error", sid: ss.sid, msg: String((e && e.message) || e), stack: e && e.stack });
  });
}

self.onmessage = function (ev) {
  var m = ev.data;
  if (m.t === "pos") {
    playhead = m.time;
    return;
  }
  if (m.t === "speech") {
    wantSpeech = !!m.on;
    return;
  }
  if (m.t === "pcm") {
    wantPcm = !!m.on;
    if (session && session.speech) session.speech.setPcm(wantPcm ? "play" : null);
    if (scan && scan.speech) scan.speech.setPcm(wantPcm ? "scan" : null);
    return;
  }
  if (m.t === "scan") {
    scanRequest(!!m.on, m.at, m.span);
    return;
  }
  if (m.t === "listen") {
    listenAudio = m.on && media && m.audio >= 0 ? media.streams[m.audio] || null : null;
    if (listenAudio) listenLoop();
    return;
  }
  queue = queue.then(async function () {
    try {
      if (m.t === "init") {
        // تجهيز مسبق: نحمّل FFmpeg وإحنا ننتظر رابط الملف
        await loadLib(m.base);
      } else if (m.t === "open") {
        // البث المباشر: ما نحلل الكلام (ما فيه مزامنة ولا سماع قدّام)
        if (m.live) m.speech = false;
        wantSpeech = !!m.speech;
        wantPcm = !!m.pcm;
        lowMemory = !!m.lowMemory;
        var info = await openFile(m);
        post({ t: "info", info: info });
      } else if (m.t === "play") {
        await play(m);
      } else if (m.t === "close") {
        if (session) session.cancel = true;
        if (src) src.close();
        diskClose();
        self.close();
      }
    } catch (e) {
      post({ t: "error", sid: m.sid, msg: String((e && e.message) || e), fatal: m.t === "open" });
    }
  });
};

// وين وصلنا: كل ثانية نرسل كم وصل من النت وكم طلب (للحالة تحت دائرة التحميل)
var lastNet = -1;
var lastStalls = 0;
setInterval(function () {
  // كل ثانية: لو انتظرنا النت وقت كافي نحدّث السرعة (أوزان: الجديد ربع)
  if (netBusy >= 400) {
    var r = (netBusyBytes * 1000) / netBusy;
    netRate = netRate ? netRate * 0.75 + r * 0.25 : r;
    netBusy = 0;
    netBusyBytes = 0;
  }
  if (netBytes === lastNet && netStalls === lastStalls) return;
  lastNet = netBytes;
  lastStalls = netStalls;
  var need = media && media.duration > 0 && src && src.size > 0 ? src.size / media.duration : 0;
  var q = src && src.st && !src.st.dead ? src.st.queued : 0;
  try { post({ t: "net", bytes: netBytes, reqs: netReqs, rate: Math.round(netRate), need: Math.round(need), stalls: netStalls, relinks: netRelinks, queued: q, disk: !!(disk && disk.ok) }); } catch (e) {}
}, 1000);

// الجوال: نرسل حجم ذاكرة المحرك كل ٥ ثواني (يظهر في تقرير الانقطاع لو التطبيق انقفل)
setInterval(function () {
  try { if (lowMemory && lib && lib.HEAPU8) post({ t: "mem", heap: lib.HEAPU8.length >> 20 }); } catch (e) {}
}, 5000);
