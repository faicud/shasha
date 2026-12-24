// شاشة بدون نت (الموقع بس): صفحة التطبيق وملفاته تنحفظ في الجهاز، والنسخة الجديدة من النت أول دايم.
// ما نلمس: الفيديو والإضافات (مواقع ثانية)، version.json، نسخة التلفزيون، وملفات التحديث.
var C = "shasha-shell-1";
var ROOT = new URL("./", self.location).pathname;
self.addEventListener("install", function () { self.skipWaiting(); });
self.addEventListener("activate", function (e) {
  e.waitUntil(caches.keys().then(function (k) { return Promise.all(k.filter(function (n) { return n.indexOf("shasha-shell") === 0 && n !== C; }).map(function (n) { return caches.delete(n); })); }).then(function () { return self.clients.claim(); }));
});
// ما نحفظ إلا رد كامل وصل لآخره (نسخة مقطوعة كانت تخرّب فتح الموقع قبل)
function keep(key, res) {
  if (!res || res.status !== 200 || res.redirected) return Promise.resolve();
  var copy = res.clone();
  return copy.arrayBuffer().then(function (b) {
    return caches.open(C).then(function (c) { return c.put(key, new Response(b, { status: 200, headers: { "Content-Type": copy.headers.get("Content-Type") || "" } })); });
  }).catch(function () {});
}
function timeout(p, ms) { return Promise.race([p, new Promise(function (_, no) { setTimeout(function () { no(new Error("slow")); }, ms); })]); }
self.addEventListener("fetch", function (e) {
  var r = e.request, u = new URL(r.url);
  if (r.method !== "GET" || u.origin !== self.location.origin || u.pathname.indexOf(ROOT) !== 0 || r.headers.get("range")) return;
  var path = u.pathname.slice(ROOT.length);
  if (/^(tv|update|beta|prev)(\/|$)|^version\.json|\.apk$/.test(path)) return;
  if (r.mode === "navigate") {
    var net = fetch(r);
    e.waitUntil(net.then(function (res) { return keep(ROOT, res); }).catch(function () {}));
    e.respondWith(timeout(net, 6000).catch(function () { return caches.match(ROOT).then(function (m) { return m || net; }); }));
    return;
  }
  if (/^(assets|engine)\/|\.(png|webmanifest)$/.test(path)) {
    var fresh = r.cache === "reload" || r.cache === "no-store";
    e.respondWith((fresh ? Promise.resolve(null) : caches.match(r.url)).then(function (m) {
      if (m) return m;
      return fetch(r).then(function (res) { e.waitUntil(keep(r.url, res)); return res; });
    }));
  }
});
self.addEventListener("message", function (e) {
  // الصفحة ترسل كل ملفاتها: نحفظها ونمسح القديم
  if (!e.data || e.data.t !== "keep") return;
  var urls = e.data.urls;
  e.waitUntil(caches.open(C).then(function (c) {
    // أول زيارة: الصفحة نفسها انفتحت قبل ما نشتغل، فنحفظها الحين
    fetch(ROOT, { cache: "no-cache" }).then(function (r) { return keep(ROOT, r); }).catch(function () {});
    return Promise.all(urls.map(function (u) { return c.match(u).then(function (m) { return m ? null : fetch(u).then(function (r) { return keep(u, r); }).catch(function () {}); }); })).then(function () {
      return c.keys().then(function (ks) { return Promise.all(ks.map(function (k) { return /\/assets\/.*\.(js|css)$/.test(k.url) && urls.indexOf(k.url) < 0 ? c.delete(k) : null; })); });
    });
  }));
});
self.addEventListener("notificationclick", function (e) {
  e.notification.close();
  e.waitUntil(self.clients.matchAll({ type: "window" }).then(function (w) { return w.length ? w[0].focus() : self.clients.openWindow(ROOT + "#/library"); }));
});
