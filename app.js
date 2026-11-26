// Mathegraph – Handy-Version: Oberfläche und Graph (Canvas mit Touch-Bedienung).
// Rechnet mit mathe.js (gleicher Rechenkern wie die Windows-App), Aufbau wie Hauptfenster.cs.
'use strict';

(() => {
  const { Parser, Format, Algebra, Numerik, Analyse, FormelFehler, Zahl, Var, Bin } = window.Mathe;
  const $ = id => document.getElementById(id);
  const ok = v => typeof v === 'number' && isFinite(v);
  const css = n => getComputedStyle(document.documentElement).getPropertyValue(n).trim();
  const FONT = '"Segoe UI", system-ui, -apple-system, Roboto, "Noto Sans", sans-serif';
  const SPEICHER = 'mathegraph.einstellungen';

  const farbe = { f: css('--f'), g: css('--g'), f1: css('--f1'), f2: css('--f2'), F: css('--F'), t: css('--t'), neg: '#E5737A' };

  // ------------------------------------------------------------------
  // Graph
  // ------------------------------------------------------------------

  const canvas = $('graph');
  const ctx = canvas.getContext('2d');
  const G = {
    W: 0, H: 0, dpr: 1, cx: 0, cy: 0, sx: 0, sy: 0,
    kurven: [],               // { name, ausdruck, farbe, text, sichtbar, gestrichelt }
    flaeche: null,            // { f, g, a, b }
    punkte: [],               // markierte Punkte { art, x, y }
    lupe: null,               // x-Wert der Anzeige (Tippen / Maus)
    meldung: null, meldungBis: 0,
    hinweis: true             // Bedienhinweis bis zur ersten Berührung
  };
  const px = x => G.W / 2 + (x - G.cx) * G.sx;
  const py = y => G.H / 2 - (y - G.cy) * G.sy;
  const wx = p => G.cx + (p - G.W / 2) / G.sx;
  const wy = p => G.cy - (p - G.H / 2) / G.sy;
  const xMin = () => G.sx > 0 ? wx(0) : -10;
  const xMax = () => G.sx > 0 ? wx(G.W) : 10;

  let rafGeplant = false;
  function neuZeichnen() {
    if (rafGeplant) return;
    rafGeplant = true;
    requestAnimationFrame(() => { rafGeplant = false; zeichne(ctx, false); });
  }

  function melde(text) {
    G.meldung = text;
    G.meldungBis = Date.now() + 2500;
    neuZeichnen();
    setTimeout(neuZeichnen, 2600);
  }

  function zuruecksetzen() {
    if (G.W <= 0) return;
    G.cx = 0; G.cy = 0;
    // ±10 in x auf breiten, ±5 auf schmalen Bildschirmen
    G.sx = G.W / (G.W < 500 ? 10 : 20);
    G.sy = G.sx;
    neuZeichnen();
  }

  function yAnpassen() {
    if (G.W <= 0 || G.H <= 0) return;
    if (G.sx <= 0) zuruecksetzen();
    const werte = [];
    for (const k of G.kurven) {
      if (!k.ausdruck || !(k.name === 'f' || (k.name === 'g' && k.sichtbar))) continue;
      for (let i = 0; i <= 400; i++) {
        const y = k.ausdruck.wert(wx(i * G.W / 400));
        if (ok(y)) werte.push(y);
      }
    }
    if (werte.length < 5) { neuZeichnen(); return; }
    werte.sort((a, b) => a - b);
    let lo = werte[Math.floor(werte.length * 0.03)], hi = werte[Math.min(werte.length - 1, Math.floor(werte.length * 0.97))];
    const span = hi - lo;
    if (lo > 0 && lo < span * 0.6) lo = 0;
    if (hi < 0 && -hi < span * 0.6) hi = 0;
    if (hi - lo < 1e-9) { lo -= 1; hi += 1; }
    const rand = (hi - lo) * 0.12;
    lo -= rand; hi += rand;
    G.cy = (lo + hi) / 2;
    G.sy = G.H / (hi - lo);
    neuZeichnen();
  }

  // Neue Formel: 1 : 1, wenn die markanten Punkte hineinpassen, sonst y nach den Punkten
  function einpassen(punkte) {
    if (G.W <= 0 || G.H <= 0) return;
    if (G.sx <= 0) zuruecksetzen();
    const a = xMin(), b = xMax();
    const ys = punkte.filter(p => p.x >= a && p.x <= b && ok(p.y)).map(p => p.y);
    if (ys.length === 0) { yAnpassen(); return; }
    ys.push(0);
    let lo = Math.min(...ys), hi = Math.max(...ys);
    const halb = G.H / (2 * G.sx);
    if (lo >= -halb * 0.85 && hi <= halb * 0.85) { G.sy = G.sx; G.cy = 0; neuZeichnen(); return; }
    const rand = (hi - lo) * 0.25;
    lo -= rand; hi += rand;
    G.cy = (lo + hi) / 2;
    G.sy = G.H / (hi - lo);
    neuZeichnen();
  }

  function groesse() {
    const r = canvas.getBoundingClientRect();
    if (r.width < 2 || r.height < 2) return;
    G.dpr = window.devicePixelRatio || 1;
    G.W = r.width; G.H = r.height;
    canvas.width = Math.round(r.width * G.dpr);
    canvas.height = Math.round(r.height * G.dpr);
    if (G.sx <= 0) zuruecksetzen();
    zeichne(ctx, false);
  }
  new ResizeObserver(groesse).observe(canvas);

  function schritt(roh) {
    const exp = Math.floor(Math.log10(roh)), m = roh / Math.pow(10, exp);
    const n = m < 1.5 ? 1 : m < 3.5 ? 2 : m < 7.5 ? 5 : 10;
    return n * Math.pow(10, exp);
  }

  function achsenText(v, st) {
    const stellen = Math.max(0, -Math.floor(Math.log10(st) + 1e-9));
    if (Math.abs(v) < st * 1e-6) return '0';
    if (Math.abs(v) >= 1e7 || stellen > 6) return Format.expo(v, 2).replace(/-/g, '−');
    return Format.dezimal(v, stellen);
  }

  function schrift(c, groesse) { c.font = groesse + 'px ' + FONT; }

  function zeichne(c, exportBild) {
    const W = G.W, H = G.H;
    c.setTransform(G.dpr, 0, 0, G.dpr, 0, 0);
    c.fillStyle = '#101010';
    c.fillRect(0, 0, W, H);
    if (G.sx <= 0 || G.sy <= 0 || W < 10 || H < 10) return;

    // Gitter
    const stX = schritt(90 / G.sx), stY = schritt(70 / G.sy);
    c.lineWidth = 1;
    for (const achse of [true, false]) {
      const st = achse ? stX : stY;
      const mant = st / Math.pow(10, Math.floor(Math.log10(st)));
      const fst = st / (Math.abs(mant - 2) < 0.01 ? 4 : 5);
      const a = achse ? wx(0) : wy(H), b = achse ? wx(W) : wy(0);
      const k0 = Math.ceil(a / fst), k1 = Math.floor(b / fst);
      if (k1 - k0 > 2000) continue;
      for (let k = k0; k <= k1; k++) {
        const v = k * fst;
        c.strokeStyle = Math.abs(v / st - Math.round(v / st)) < 1e-6 ? '#242424' : '#181818';
        c.beginPath();
        if (achse) { const p = Math.round(px(v)) + 0.5; c.moveTo(p, 0); c.lineTo(p, H); }
        else { const p = Math.round(py(v)) + 0.5; c.moveTo(0, p); c.lineTo(W, p); }
        c.stroke();
      }
    }

    // Fläche
    const axY = py(0), axX = px(0);
    if (G.flaeche) {
      const { f, g, a, b } = G.flaeche;
      const lo = Math.min(a, b), hi = Math.max(a, b);
      const p0 = Math.max(-1, Math.floor(px(lo))), p1 = Math.min(W + 1, Math.ceil(px(hi)));
      for (let p = p0; p < p1; p++) {
        const x = Math.max(lo, Math.min(hi, wx(p + 0.5)));
        const y = f.wert(x), y2 = g ? g.wert(x) : 0;
        if (!ok(y) || !ok(y2)) continue;
        const q = Math.max(-10, Math.min(H + 10, py(y))), q2 = Math.max(-10, Math.min(H + 10, py(y2)));
        c.fillStyle = y >= y2 ? 'rgba(111,168,245,.24)' : 'rgba(229,115,122,.24)';
        c.fillRect(p, Math.min(q, q2), 1, Math.abs(q - q2));
      }
      c.strokeStyle = '#9E9E9E';
      c.setLineDash([5, 4]);
      c.beginPath();
      c.moveTo(px(lo), 0); c.lineTo(px(lo), H);
      c.moveTo(px(hi), 0); c.lineTo(px(hi), H);
      c.stroke();
      c.setLineDash([]);
    }

    // Achsen
    c.strokeStyle = '#6B6B6B';
    c.beginPath();
    if (axY >= 0 && axY <= H) { c.moveTo(0, Math.round(axY) + 0.5); c.lineTo(W, Math.round(axY) + 0.5); }
    if (axX >= 0 && axX <= W) { c.moveTo(Math.round(axX) + 0.5, 0); c.lineTo(Math.round(axX) + 0.5, H); }
    c.stroke();
    schrift(c, 11);
    c.fillStyle = '#6B6B6B';
    c.textBaseline = 'top';
    const th = 13;
    const ly = Math.max(4, Math.min(H - th - 4, axY + 4));
    let k0 = Math.ceil(wx(0) / stX), k1 = Math.floor(wx(W) / stX);
    for (let k = k0; k <= k1 && k1 - k0 < 500; k++) {
      if (k === 0) continue;
      const s = achsenText(k * stX, stX);
      c.fillText(s, px(k * stX) - c.measureText(s).width / 2, ly);
    }
    k0 = Math.ceil(wy(H) / stY); k1 = Math.floor(wy(0) / stY);
    for (let k = k0; k <= k1 && k1 - k0 < 500; k++) {
      if (k === 0) continue;
      const s = achsenText(k * stY, stY), tw = c.measureText(s).width;
      const lx = Math.max(4, Math.min(W - tw - 4, axX - tw - 4));
      c.fillText(s, lx, py(k * stY) - th / 2);
    }
    if (axX >= 0 && axX <= W && axY >= 0 && axY <= H) c.fillText('0', axX - c.measureText('0').width - 3, axY + 3);

    // Kurven (f zuletzt, damit sie oben liegt)
    for (let i = G.kurven.length - 1; i >= 0; i--) {
      const k = G.kurven[i];
      if (k.sichtbar && k.ausdruck) zeichneKurve(c, k);
    }
    zeichnePunkte(c);
    if (!exportBild && G.lupe !== null && ok(G.lupe)) zeichneLupe(c);
    zeichneLegende(c);

    if (!exportBild) {
      let text = null;
      if (G.meldung && Date.now() < G.meldungBis) text = G.meldung;
      else if (G.hinweis) text = W < 520 ? 'Ziehen · 2 Finger: Zoom · Tippen: Werte · lange drücken: Tangente'
        : 'Ziehen: verschieben · zwei Finger/Mausrad: zoomen · tippen: Werte · lange drücken/Rechtsklick: Tangente · doppelt: zurücksetzen';
      if (text) {
        schrift(c, 11.5);
        const tw = c.measureText(text).width;
        const x = Math.max(6, W - tw - 10), y = H - 22;
        c.fillStyle = 'rgba(16,16,16,.9)';
        c.fillRect(x - 6, y - 3, Math.min(tw, W - 12) + 12, 19);
        c.fillStyle = G.meldung && Date.now() < G.meldungBis ? '#EDEDED' : '#6B6B6B';
        c.fillText(text, x, y, W - 12);
      }
    }
  }

  function zeichneKurve(c, k) {
    const W = G.W, H = G.H, f = k.ausdruck;
    c.strokeStyle = k.farbe;
    c.lineWidth = k.gestrichelt ? 1.6 : 2.2;
    c.lineJoin = 'round';
    c.setLineDash(k.gestrichelt ? [6, 4] : []);
    c.beginPath();
    let offen = false, last = NaN;
    const d = 0.5;
    for (let p = -1; p <= W + 1; p += d) {
      const y = f.wert(wx(p));
      if (!ok(y)) { offen = false; last = NaN; continue; }
      const q = py(y);
      if (offen && Math.abs(q - last) > H) {
        // Sprungstelle (tan, 1/x): liegt der Mittelpunkt nicht dazwischen, Linie trennen
        const pm = py(f.wert(wx(p - d / 2)));
        if (Number.isNaN(pm) || pm < Math.min(q, last) - 1 || pm > Math.max(q, last) + 1) offen = false;
      }
      const qq = Math.max(-10 * H, Math.min(11 * H, q));
      if (offen) c.lineTo(p, qq); else { c.moveTo(p, qq); offen = true; }
      last = q;
    }
    c.stroke();
    c.setLineDash([]);
  }

  function zeichnePunkte(c) {
    const sichtbar = G.punkte.filter(p => ok(p.x) && ok(p.y)).map(p => ({ p, x: px(p.x), y: py(p.y) }))
      .filter(q => q.x > -10 && q.x < G.W + 10 && q.y > -10 && q.y < G.H + 10);
    const texte = sichtbar.length <= 20;
    schrift(c, 11.5);
    c.textBaseline = 'top';
    for (const q of sichtbar) {
      c.beginPath();
      c.arc(q.x, q.y, 4.5, 0, Math.PI * 2);
      c.fillStyle = '#E6E6E6';
      c.fill();
      c.lineWidth = 2;
      c.strokeStyle = '#101010';
      c.stroke();
      if (!texte || q.p.art === 'N') continue;
      const t = Format.punkt(q.p.art, q.p.x, q.p.y).split(' | ').join('|');
      const tw = c.measureText(t).width;
      let tx = q.x + 7, ty = q.y - 19;
      if (tx + tw > G.W - 4) tx = q.x - 7 - tw;
      if (ty < 4) ty = q.y + 6;
      c.fillStyle = 'rgba(16,16,16,.8)';
      c.fillRect(tx - 2, ty - 1, tw + 4, 16);
      c.fillStyle = '#EDEDED';
      c.fillText(t, tx, ty);
    }
  }

  function box(c, zeilen, x, y, unten) {
    schrift(c, 12.5);
    const zh = 18, pad = 8, strich = 18;
    let w = 0;
    for (const z of zeilen) w = Math.max(w, c.measureText(z[0]).width);
    w = Math.min(w + strich + 2 * pad, G.W - 2 * x);
    const h = zeilen.length * zh + 2 * pad;
    if (unten) y -= h;
    c.fillStyle = 'rgba(26,26,26,.86)';
    c.strokeStyle = '#333333';
    c.lineWidth = 1;
    c.beginPath();
    if (c.roundRect) c.roundRect(x + 0.5, y + 0.5, w, h, 6); else c.rect(x + 0.5, y + 0.5, w, h);
    c.fill();
    c.stroke();
    c.textBaseline = 'middle';
    zeilen.forEach(([t, f], i) => {
      const zy = y + pad + i * zh + zh / 2;
      c.strokeStyle = f;
      c.lineWidth = 2.5;
      c.beginPath();
      c.moveTo(x + pad, zy); c.lineTo(x + pad + strich - 6, zy);
      c.stroke();
      c.fillStyle = '#EDEDED';
      c.fillText(t, x + pad + strich, zy + 0.5, w - 2 * pad - strich);
    });
    c.textBaseline = 'top';
  }

  function zeichneLegende(c) {
    const zeilen = G.kurven.filter(k => k.sichtbar && k.ausdruck).map(k => [k.text, k.farbe]);
    // schmal: unter die Knöpfe oben rechts
    if (zeilen.length) box(c, zeilen, 8, G.W < 520 ? 44 : 8, false);
  }

  function zeichneLupe(c) {
    const x = G.lupe, p = px(x);
    if (p < 0 || p > G.W) return;
    c.strokeStyle = '#4A4A4A';
    c.lineWidth = 1;
    c.setLineDash([2, 3]);
    c.beginPath(); c.moveTo(p, 0); c.lineTo(p, G.H); c.stroke();
    c.setLineDash([]);
    const zeilen = [['x = ' + Format.dezimal(x, 4), '#9E9E9E']];
    for (const k of G.kurven) {
      if (!k.sichtbar || !k.ausdruck) continue;
      const y = k.ausdruck.wert(x);
      if (ok(y)) {
        const q = py(y);
        if (q > -5 && q < G.H + 5) { c.beginPath(); c.arc(p, q, 4.5, 0, Math.PI * 2); c.fillStyle = k.farbe; c.fill(); }
      }
      zeilen.push([k.name + '(x) = ' + (ok(y) ? Format.dezimal(y, 4) : 'nicht definiert'), k.farbe]);
    }
    box(c, zeilen, 8, G.H - 30, true);
  }

  // ---------- Touch, Maus ----------

  const zeiger = new Map();
  let zug = null, pinch = null, langTimer = 0, letzterTipp = { t: 0, x: 0, y: 0 };

  function lokal(e) { const r = canvas.getBoundingClientRect(); return { x: e.clientX - r.left, y: e.clientY - r.top }; }

  function zugStarten(p) { zug = { x0: p.x, y0: p.y, cx: G.cx, cy: G.cy, t: Date.now(), bewegt: false, lang: false }; }

  function pinchStarten() {
    const [a, b] = [...zeiger.values()];
    const mx = (a.x + b.x) / 2, my = (a.y + b.y) / 2;
    pinch = { d0: Math.hypot(a.x - b.x, a.y - b.y) || 1, wx: wx(mx), wy: wy(my), sx: G.sx, sy: G.sy };
  }

  canvas.addEventListener('pointerdown', e => {
    if (e.button === 2) return;
    try { canvas.setPointerCapture(e.pointerId); } catch (err) { }
    const p = lokal(e);
    zeiger.set(e.pointerId, p);
    if (G.hinweis) { G.hinweis = false; neuZeichnen(); }
    clearTimeout(langTimer);
    if (zeiger.size === 1) {
      zugStarten(p);
      if (e.pointerType !== 'mouse')
        langTimer = setTimeout(() => {
          if (zug && !zug.bewegt && zeiger.size === 1) {
            zug.lang = true;
            if (navigator.vibrate) navigator.vibrate(20);
            tangenteBei(wx(zug.x0));
          }
        }, 550);
    } else if (zeiger.size === 2) { zug = null; pinchStarten(); }
  });

  canvas.addEventListener('pointermove', e => {
    const p = lokal(e);
    if (!zeiger.has(e.pointerId)) {
      if (e.pointerType === 'mouse') { G.lupe = wx(p.x); neuZeichnen(); }   // Maus ohne Taste: Werte zeigen
      return;
    }
    zeiger.set(e.pointerId, p);
    if (zeiger.size === 2 && pinch) {
      const [a, b] = [...zeiger.values()];
      const r = Math.max(0.05, Math.min(20, Math.hypot(a.x - b.x, a.y - b.y) / pinch.d0));
      const mx = (a.x + b.x) / 2, my = (a.y + b.y) / 2;
      G.sx = Math.max(1e-6, Math.min(1e9, pinch.sx * r));
      G.sy = Math.max(1e-6, Math.min(1e9, pinch.sy * r));
      G.cx = pinch.wx - (mx - G.W / 2) / G.sx;
      G.cy = pinch.wy + (my - G.H / 2) / G.sy;
      neuZeichnen();
    } else if (zeiger.size === 1 && zug) {
      const dx = p.x - zug.x0, dy = p.y - zug.y0;
      if (!zug.bewegt && Math.hypot(dx, dy) > 6) { zug.bewegt = true; clearTimeout(langTimer); }
      if (zug.bewegt) {
        G.cx = zug.cx - dx / G.sx;
        G.cy = zug.cy + dy / G.sy;
        if (e.pointerType === 'mouse') G.lupe = null;
        neuZeichnen();
      }
    }
  });

  function zeigerEnde(e, abbruch) {
    if (!zeiger.has(e.pointerId)) return;
    const p = zeiger.get(e.pointerId);
    zeiger.delete(e.pointerId);
    clearTimeout(langTimer);
    if (zeiger.size === 1) {           // von zwei auf einen Finger: ohne Sprung weiter verschieben
      pinch = null;
      zugStarten([...zeiger.values()][0]);
      zug.bewegt = true;
      return;
    }
    if (zeiger.size === 0) {
      pinch = null;
      if (!abbruch && zug && !zug.bewegt && !zug.lang && Date.now() - zug.t < 450) {
        const jetzt = Date.now();
        if (jetzt - letzterTipp.t < 320 && Math.hypot(p.x - letzterTipp.x, p.y - letzterTipp.y) < 30) {
          G.lupe = null;
          zuruecksetzen();
          einpassen(S.kdPunkte);
          letzterTipp.t = 0;
        } else {
          G.lupe = wx(p.x);           // Tippen: Werte an dieser Stelle
          letzterTipp = { t: jetzt, x: p.x, y: p.y };
          neuZeichnen();
        }
      }
      zug = null;
    }
  }
  canvas.addEventListener('pointerup', e => zeigerEnde(e, false));
  canvas.addEventListener('pointercancel', e => zeigerEnde(e, true));
  canvas.addEventListener('pointerleave', e => { if (e.pointerType === 'mouse' && !zeiger.size) { G.lupe = null; neuZeichnen(); } });
  canvas.addEventListener('contextmenu', e => { e.preventDefault(); tangenteBei(wx(lokal(e).x)); });
  canvas.addEventListener('dblclick', e => { e.preventDefault(); zuruecksetzen(); einpassen(S.kdPunkte); });

  canvas.addEventListener('wheel', e => {
    e.preventDefault();
    const p = lokal(e);
    const f = e.deltaY < 0 ? 1.2 : 1 / 1.2;
    const nurY = e.ctrlKey, nurX = e.shiftKey;
    const mx = wx(p.x), my = wy(p.y);
    if (!nurY && G.sx * f > 1e-6 && G.sx * f < 1e9) { G.sx *= f; G.cx = mx - (p.x - G.W / 2) / G.sx; }
    if (!nurX && G.sy * f > 1e-6 && G.sy * f < 1e9) { G.sy *= f; G.cy = my + (p.y - G.H / 2) / G.sy; }
    neuZeichnen();
  }, { passive: false });

  $('gAnpassen').onclick = () => yAnpassen();
  $('gGleich').onclick = () => { if (G.sx > 0) { G.sy = G.sx; neuZeichnen(); } };
  $('gReset').onclick = () => { zuruecksetzen(); einpassen(S.kdPunkte); };
  $('gBild').onclick = () => bildTeilen();

  async function bildTeilen() {
    const c = document.createElement('canvas');
    c.width = canvas.width; c.height = canvas.height;
    zeichne(c.getContext('2d'), true);
    const blob = await new Promise(r => c.toBlob(r, 'image/png'));
    if (!blob) return;
    const datei = new File([blob], 'Mathegraph.png', { type: 'image/png' });
    try {
      if (navigator.canShare && navigator.canShare({ files: [datei] })) {
        await navigator.share({ files: [datei], title: 'Mathegraph' });
        return;
      }
    } catch (err) { if (err && err.name === 'AbortError') return; }
    const a = document.createElement('a');
    a.href = URL.createObjectURL(blob);
    a.download = 'Mathegraph.png';
    document.body.appendChild(a);
    a.click();
    a.remove();
    setTimeout(() => URL.revokeObjectURL(a.href), 5000);
    melde('Bild gespeichert');
  }

  // ------------------------------------------------------------------
  // Oberfläche
  // ------------------------------------------------------------------

  const S = { f: null, g: null, f1: null, f2: null, F: null, kdPunkte: [], tanPunkt: null };
  const K = {
    f: { name: 'f', farbe: farbe.f, sichtbar: true },
    g: { name: 'g', farbe: farbe.g, sichtbar: false },
    f1: { name: "f'", farbe: farbe.f1, sichtbar: false },
    f2: { name: "f''", farbe: farbe.f2, sichtbar: false },
    F: { name: 'F', farbe: farbe.F, sichtbar: false },
    t: { name: 't', farbe: farbe.t, sichtbar: false, gestrichelt: true }
  };
  G.kurven = [K.f, K.g, K.f1, K.f2, K.F, K.t];

  // Schalter
  const istAn = el => el.getAttribute('aria-pressed') === 'true';
  function setze(el, an, still) {
    if (istAn(el) === an) return;
    el.setAttribute('aria-pressed', an ? 'true' : 'false');
    if (!still && el._wechsel) el._wechsel();
  }
  function schalter(id, wechsel) {
    const el = $(id);
    el._wechsel = () => { wechsel(); speichern(); };
    el.addEventListener('click', () => setze(el, !istAn(el)));
    return el;
  }

  // Umschalter (Reiter, Modus)
  function segmente(id, wechsel) {
    const knoepfe = [...$(id).children];
    const obj = {
      get wert() { return knoepfe.findIndex(k => k.classList.contains('sel')); },
      set wert(i) { knoepfe.forEach((k, j) => k.classList.toggle('sel', j === i)); }
    };
    knoepfe.forEach((k, i) => k.addEventListener('click', () => { if (obj.wert !== i) { obj.wert = i; wechsel(i); speichern(); } }));
    return obj;
  }

  const seiten = [...document.querySelectorAll('.reiterseite')];
  const reiter = segmente('reiter', i => seiten.forEach((s, j) => s.classList.toggle('sichtbar', j === i)));
  const flModus = segmente('flModus', i => {
    $('flGrenzen').textContent = i === 0 ? '→ äußere Nullstellen als Grenzen' : '→ äußere Schnittpunkte als Grenzen';
    flaecheRechnen();
  });

  const f1An = schalter('f1An', () => { K.f1.sichtbar = istAn(f1An) && !!S.f1; neuZeichnen(); });
  const f2An = schalter('f2An', () => { K.f2.sichtbar = istAn(f2An) && !!S.f2; neuZeichnen(); });
  const FAn = schalter('FAn', () => { K.F.sichtbar = istAn(FAn) && !!S.F; neuZeichnen(); });
  const kdAn = schalter('kdAn', () => markieren());
  const tanAn = schalter('tanAn', () => { K.t.sichtbar = istAn(tanAn) && !!K.t.ausdruck; markieren(); });
  const flAn = schalter('flAn', () => flaecheRechnen());

  // HTML-sicher
  const esc = s => String(s).replace(/[&<>"]/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]));
  const zeilenHtml = (zeilen, klasse) => zeilen.map(z => '<div' + (klasse ? ' class="' + klasse + '"' : '') + '>' + esc(z) + '</div>').join('');

  function liste(teile) {
    if (teile.length === 0) return 'keine';
    if (teile.length > 6) return teile.slice(0, 6).join('; ') + ' … (' + teile.length + ' insgesamt)';
    return teile.join('; ');
  }

  function mitExakt(w) {
    const s = Format.dezimal(w, 6), ex = Format.exakt(w);
    return ex !== null ? s + '  (= ' + ex + ')' : s;
  }

  // Zahl für ein Eingabefeld: ganze Zahl, exakter Wert (√3, 3π/2) oder alle Stellen
  function grenztext(v) {
    if (v === Math.round(v) && Math.abs(v) < 1e15) return Format.zahlText(v);
    const ex = Format.exakt(v);
    if (ex !== null) return ex;
    return String(v).replace('.', ',').replace(/-/g, '−');
  }

  // Zahl aus einem Feld (auch pi, 2pi, sqrt(2)); liefert { wert } oder { fehler }
  function zahl(id, name) {
    try {
      const a = Parser.lies($(id).value);
      if (a.enthaelt(null)) return { fehler: '„' + name + '“ darf kein x enthalten.' };
      const w = a.wert(0);
      if (!ok(w)) return { fehler: '„' + name + '“ ist keine Zahl.' };
      return { wert: w };
    } catch (err) {
      if (err instanceof FormelFehler) return { fehler: name + ': ' + err.message };
      throw err;
    }
  }

  // ---------- Rechnen ----------

  function zeichnen() {
    clearTimeout(verzoegerung);
    let nf, ng = null;
    try { nf = Parser.lies($('fIn').value); }
    catch (err) { if (!(err instanceof FormelFehler)) throw err; return fehler('f(x): ' + err.message); }
    if ($('gIn').value.trim().length > 0) {
      try { ng = Parser.lies($('gIn').value); }
      catch (err) { if (!(err instanceof FormelFehler)) throw err; return fehler('g(x): ' + err.message); }
    }
    const neu = !S.f || nf.schluessel() !== S.f.schluessel() || (ng === null) !== (S.g === null) ||
      (ng !== null && ng.schluessel() !== S.g.schluessel());
    S.f = nf; S.g = ng;
    const m = $('meldung');
    m.classList.remove('fehler');
    m.textContent = 'Erkannt: f(x) = ' + S.f + (S.g ? '\ng(x) = ' + S.g : '');

    try { S.f1 = Algebra.ableiten(S.f, 'x'); } catch (e) { S.f1 = null; }
    try { S.f2 = S.f1 ? Algebra.ableiten(S.f1, 'x') : null; } catch (e) { S.f2 = null; }
    try { S.F = Algebra.integrieren(S.f); } catch (e) { S.F = null; }

    $('ablText').innerHTML = S.f1 ? zeilenHtml(["f'(x) = " + S.f1, "f''(x) = " + S.f2]) : zeilenHtml(['Ableitung nicht möglich.'], 'leise');
    $('stammText').innerHTML = S.F ? zeilenHtml(['F(x) = ' + S.F + ' + C'])
      : zeilenHtml(['Keine Stammfunktion in geschlossener Form gefunden. Flächen werden dann numerisch berechnet.'], 'leise');
    $('ablUebernehmen').disabled = !S.f1;
    $('stammUebernehmen').disabled = !S.F;

    K.f.ausdruck = S.f; K.f.text = 'f(x) = ' + S.f;
    K.g.ausdruck = S.g; K.g.sichtbar = !!S.g; K.g.text = 'g(x) = ' + S.g;
    K.f1.ausdruck = S.f1; K.f1.text = "f'(x) = " + S.f1; K.f1.sichtbar = istAn(f1An) && !!S.f1;
    K.f2.ausdruck = S.f2; K.f2.text = "f''(x) = " + S.f2; K.f2.sichtbar = istAn(f2An) && !!S.f2;
    K.F.ausdruck = S.F; K.F.text = 'F(x) = ' + S.F; K.F.sichtbar = istAn(FAn) && !!S.F;

    // Weitere Funktionen: leere Felder zeichnen nichts, fehlerhafte werden übersprungen und gemeldet
    let fehlerWeitere = null;
    for (const z of weitere) {
      z.kurve.ausdruck = null;
      z.kurve.sichtbar = false;
      if (z.input.value.trim().length === 0) continue;
      try {
        z.kurve.ausdruck = Parser.lies(z.input.value);
        z.kurve.text = z.name + '(x) = ' + z.kurve.ausdruck;
        z.kurve.sichtbar = true;
      } catch (err) {
        if (!(err instanceof FormelFehler)) throw err;
        if (fehlerWeitere === null) fehlerWeitere = z.name + '(x): ' + err.message;
      }
    }
    if (fehlerWeitere !== null) fehler(fehlerWeitere);

    tabelle();
    untersuchen();
    if (neu) einpassen(S.kdPunkte);
    tangente();
    flaecheRechnen();
    markieren();
    speichern();
  }

  function fehler(text) {
    const m = $('meldung');
    m.classList.add('fehler');
    m.textContent = text;
  }

  function tabelle() {
    if (!S.f) return;
    const a = zahl('tabStart', 'ab x'), s = zahl('tabSchritt', 'Schritt');
    const ziel = $('tabelle');
    if (a.fehler || s.fehler) { ziel.innerHTML = zeilenHtml([a.fehler || s.fehler], 'ergebnis warn'); return; }
    if (s.wert <= 0) { ziel.innerHTML = zeilenHtml(['Der Schritt muss größer als 0 sein.'], 'ergebnis warn'); return; }
    const zelle = v => {
      if (!ok(v)) return '–';
      const t = Format.dezimal(v, 4);
      return t.length > 10 ? Format.expo(v, 3).replace(/-/g, '−') : t;
    };
    let h = '<table><thead><tr><th>x</th><th>f(x)</th><th>f\'(x)</th>' + (S.g ? '<th>g(x)</th>' : '') + '</tr></thead><tbody>';
    for (let i = 0; i < 12; i++) {
      const x = Math.round((a.wert + i * s.wert) * 1e10) / 1e10;
      h += '<tr><td>' + esc(zelle(x)) + '</td><td>' + esc(zelle(S.f.wert(x))) + '</td><td>' +
        esc(zelle(S.f1 ? S.f1.wert(x) : NaN)) + '</td>' + (S.g ? '<td>' + esc(zelle(S.g.wert(x))) + '</td>' : '') + '</tr>';
    }
    ziel.innerHTML = h + '</tbody></table>';
  }

  function untersuchen() {
    S.kdPunkte = [];
    if (!S.f) return;
    const ziel = $('kdText');
    if (!S.f1 || !S.f2) { ziel.innerHTML = zeilenHtml(['Für diese Funktion nicht möglich.'], 'leise'); return; }
    const av = zahl('kdVon', 'von'), bv = zahl('kdBis', 'bis');
    if (av.fehler || bv.fehler) { ziel.innerHTML = zeilenHtml([av.fehler || bv.fehler], 'warn'); return; }
    let a = av.wert, b = bv.wert;
    if (a === b) { ziel.innerHTML = zeilenHtml(['„von“ und „bis“ sind gleich.'], 'warn'); return; }
    if (a > b) [a, b] = [b, a];
    const u = Analyse.untersuche(S.f, S.f1, S.f2, a, b);
    const z = [];
    z.push('Symmetrie: ' + u.symmetrie);
    z.push('y-Achsenabschnitt: ' + (ok(u.yAchse) ? Format.punkt('Sy', 0, u.yAchse) : 'keiner'));
    z.push('Nullstellen: ' + liste(u.nullstellen.map(Format.wert)));
    z.push('Hochpunkte: ' + liste(u.extrema.filter(p => p.art === 'H').map(p => Format.punkt('H', p.x, p.y))));
    z.push('Tiefpunkte: ' + liste(u.extrema.filter(p => p.art === 'T').map(p => Format.punkt('T', p.x, p.y))));
    z.push('Wendepunkte: ' + liste(u.wendepunkte.filter(p => p.art === 'W').map(p => Format.punkt('W', p.x, p.y))));
    if (u.wendepunkte.some(p => p.art === 'SP'))
      z.push('Sattelpunkte: ' + liste(u.wendepunkte.filter(p => p.art === 'SP').map(p => Format.punkt('SP', p.x, p.y))));
    z.push('Polstellen: ' + liste(u.polstellen.map(p => 'x = ' + Format.wert(p))));
    let sp = null;
    if (S.g) {
      sp = Analyse.schnittpunkte(S.f, S.g, a, b);
      z.push('Schnittpunkte mit g: ' + liste(sp.map(p => Format.punkt('S', p.x, p.y))));
    }
    ziel.innerHTML = zeilenHtml(z) + zeilenHtml(['(gesucht von ' + Format.dezimal(a, 4) + ' bis ' + Format.dezimal(b, 4) + ')'], 'leise');

    for (const x of u.nullstellen) S.kdPunkte.push({ art: 'N', x, y: 0 });
    S.kdPunkte.push(...u.extrema, ...u.wendepunkte);
    if (ok(u.yAchse) && u.nullstellen.indexOf(0) < 0 && !u.extrema.concat(u.wendepunkte).some(p => p.x === 0))
      S.kdPunkte.push({ art: 'Sy', x: 0, y: u.yAchse });
    if (sp) for (const p of sp) S.kdPunkte.push({ art: 'S', x: p.x, y: p.y });
  }

  function tangente() {
    S.tanPunkt = null;
    K.t.ausdruck = null;
    K.t.sichtbar = false;
    if (!S.f) return;
    const ziel = $('tanText');
    const xv = zahl('tanX', 'x₀');
    if (xv.fehler) { ziel.innerHTML = zeilenHtml([xv.fehler], 'warn'); return; }
    const x0 = xv.wert, y0 = S.f.wert(x0), m = S.f1 ? S.f1.wert(x0) : NaN;
    if (!ok(y0)) { ziel.innerHTML = zeilenHtml(['f ist bei x₀ = ' + Format.dezimal(x0, 4) + ' nicht definiert.'], 'warn'); return; }
    if (!ok(m)) { ziel.innerHTML = zeilenHtml(['f ist bei x₀ = ' + Format.dezimal(x0, 4) + ' nicht differenzierbar.'], 'warn'); return; }
    const b = y0 - m * x0;
    K.t.ausdruck = new Bin('+', new Bin('*', new Zahl(m), new Var('x')), new Zahl(b));
    K.t.text = 't(x) = ' + Format.gerade(m, b);
    K.t.sichtbar = istAn(tanAn);
    S.tanPunkt = { art: 'B', x: x0, y: y0 };
    ziel.innerHTML = zeilenHtml([
      'Berührpunkt: ' + Format.punkt('B', x0, y0),
      'Steigung: m = f\'(' + Format.dezimal(x0, 4) + ') = ' + Format.wert(m),
      'Tangente: y = ' + Format.gerade(m, b),
      'Normale: ' + (Math.abs(m) < 1e-12 ? 'x = ' + Format.dezimal(x0, 4) : 'y = ' + Format.gerade(-1 / m, y0 + x0 / m)),
      'Steigungswinkel: ' + Format.dezimal(Math.atan(m) * 180 / Math.PI, 2) + '°'
    ]) + zeilenHtml(['Tipp: Lange auf den Graph drücken setzt x₀.'], 'leise');
  }

  function tangenteBei(x) {
    $('tanX').value = Format.dezimal(x, 2);
    setze(tanAn, true, true);
    reiter.wert = 1;
    seiten.forEach((s, j) => s.classList.toggle('sichtbar', j === 1));
    tangente();
    markieren();
    speichern();
    melde('Tangente bei x = ' + Format.dezimal(x, 2));
  }

  function markieren() {
    const l = [];
    if (istAn(kdAn)) l.push(...S.kdPunkte);
    if (istAn(tanAn) && S.tanPunkt) l.push(S.tanPunkt);
    G.punkte = l;
    neuZeichnen();
  }

  function grenzenAusKurve() {
    if (!S.f) return;
    const zwischen = flModus.wert === 1, ziel = $('flText');
    if (zwischen && !S.g) { ziel.innerHTML = zeilenHtml(['Bitte zuerst oben g(x) eingeben.'], 'warn'); return; }
    const a = xMin(), b = xMax();
    let xs;
    if (zwischen) xs = Analyse.schnittpunkte(S.f, S.g, a, b).map(p => p.x);
    else xs = S.f1 && S.f2 ? Analyse.untersuche(S.f, S.f1, S.f2, a, b).nullstellen : [];
    if (xs.length < 2) {
      ziel.innerHTML = zeilenHtml(['Im sichtbaren Bereich gibt es weniger als zwei ' + (zwischen ? 'Schnittpunkte.' : 'Nullstellen.') +
        ' Verschiebe oder verkleinere den Graph.'], 'warn');
      return;
    }
    $('flVon').value = grenztext(xs[0]);
    $('flBis').value = grenztext(xs[xs.length - 1]);
    if (!istAn(flAn)) setze(flAn, true); else flaecheRechnen();
  }

  function flaecheRechnen() {
    G.flaeche = null;
    neuZeichnen();
    const ziel = $('flText');
    const zwischen = flModus.wert === 1;
    if (!istAn(flAn)) {
      ziel.innerHTML = zeilenHtml(['Grenzen eingeben und „Fläche berechnen“ drücken. Auch pi, 2pi oder sqrt(2) sind als Grenzen möglich.',
        'Zusätzlich: Mittelwert, Bogenlänge und Rotationsvolumen.'], 'leise');
      return;
    }
    if (!S.f) { ziel.innerHTML = ''; return; }
    if (zwischen && !S.g) { ziel.innerHTML = zeilenHtml(['Für die Fläche zwischen zwei Kurven bitte oben g(x) eingeben.'], 'warn'); return; }
    const av = zahl('flVon', 'von'), bv = zahl('flBis', 'bis');
    if (av.fehler || bv.fehler) { ziel.innerHTML = zeilenHtml([av.fehler || bv.fehler], 'warn'); return; }
    const a = av.wert, b = bv.wert;
    if (a === b) { ziel.innerHTML = zeilenHtml(['Die Grenzen sind gleich – die Fläche ist 0.'], 'warn'); return; }

    const h = zwischen ? new Bin('-', S.f, S.g) : S.f;
    let stamm = S.F;
    if (zwischen) { try { stamm = Algebra.integrieren(h); } catch (e) { stamm = null; } }
    const r = Numerik.flaeche(h, stamm, a, b);
    if (r.fehler !== null) {
      ziel.innerHTML = zeilenHtml([zwischen ? r.fehler.replace('f(x)', 'f(x) − g(x)') : r.fehler], 'warn');
      return;
    }
    const ta = Format.dezimal(a, 4), tb = Format.dezimal(b, 4), z = [];
    if (zwischen) {
      z.push('∫ (f − g) dx von ' + ta + ' bis ' + tb + ' = ' + mitExakt(r.integral));
      z.push('Fläche zwischen f und g = ' + mitExakt(r.flaeche));
      if (r.oben > 1e-12 && r.unten > 1e-12) z.push('f über g: ' + Format.dezimal(r.oben, 6) + ', g über f: ' + Format.dezimal(r.unten, 6));
      if (r.nullstellen.length) z.push('Schnittstellen dazwischen: ' + liste(r.nullstellen.map(x => Format.dezimal(x, 4))));
    } else {
      z.push('∫ f(x) dx von ' + ta + ' bis ' + tb + ' = ' + mitExakt(r.integral));
      z.push('Fläche zwischen Kurve und x-Achse = ' + mitExakt(r.flaeche));
      if (r.oben > 1e-12 && r.unten > 1e-12) z.push('oberhalb ' + Format.dezimal(r.oben, 6) + ', unterhalb ' + Format.dezimal(r.unten, 6));
      if (r.nullstellen.length) z.push('Nullstellen dazwischen: ' + liste(r.nullstellen.map(x => Format.dezimal(x, 4))));
      z.push('Mittelwert von f: ' + Format.wert(r.integral / (b - a)));
      const v = Numerik.volumen(S.f, a, b);
      if (ok(v)) z.push('Rotationsvolumen um die x-Achse: ' + mitExakt(v));
    }
    if (S.f1) {
      const s = Numerik.bogenlaenge(S.f1, a, b);
      if (ok(s)) z.push('Bogenlänge von f: ' + Format.dezimal(s, 6));
    }
    ziel.innerHTML = zeilenHtml(z) + zeilenHtml([r.exakt ? 'Integral exakt über die Stammfunktion berechnet.'
      : 'Integral numerisch berechnet (Simpson-Verfahren).'], 'leise');
    G.flaeche = { f: S.f, g: zwischen ? S.g : null, a, b };
    neuZeichnen();
  }

  // ---------- Eingaben ----------

  let verzoegerung = 0, letztesFeld = $('fIn');
  function formelfeld(el) {
    el.addEventListener('input', () => { clearTimeout(verzoegerung); verzoegerung = setTimeout(zeichnen, 600); });
    el.addEventListener('keydown', e => { if (e.key === 'Enter') { e.preventDefault(); zeichnen(); el.blur(); } });
    el.addEventListener('focus', () => { letztesFeld = el; });
    el.dataset.formel = '1';
  }
  formelfeld($('fIn'));
  formelfeld($('gIn'));

  // ---------- Weitere Funktionen h, k, p … ----------

  const WEITERE = [['h', '#5CC8D6'], ['k', '#F5EB5A'], ['p', '#F08A6B'], ['q', '#A6D86B'], ['r', '#F2F2F2'], ['s', '#9FA8F0']];
  const weitere = [];   // { name, zeile, input, kurve }

  function kurvenOrdnen() {
    // f, g, weitere, f', f'', F, Tangente (f wird zuletzt, also oben gezeichnet)
    G.kurven = [K.f, K.g, ...weitere.map(z => z.kurve), K.f1, K.f2, K.F, K.t];
    $('neueFunktion').style.display = weitere.length < WEITERE.length ? '' : 'none';
    neuZeichnen();
  }

  function weitereDazu(formel, fokus, wunsch) {
    const frei = WEITERE.filter(([n]) => !weitere.some(z => z.name === n));
    if (frei.length === 0) return;
    const [name, farbe] = frei.find(([n]) => n === wunsch) || frei[0];
    const zeile = document.createElement('div');
    zeile.className = 'eingabe g';
    const label = document.createElement('label');
    label.textContent = name + '(x) =';
    label.style.color = farbe;
    const input = document.createElement('input');
    for (const [k, v] of [['autocomplete', 'off'], ['autocapitalize', 'off'], ['autocorrect', 'off'], ['spellcheck', 'false'], ['enterkeyhint', 'done']])
      input.setAttribute(k, v);
    input.value = formel;
    input.id = 'w_' + name;
    label.htmlFor = input.id;
    const weg = document.createElement('button');
    weg.type = 'button';
    weg.className = 'weg';
    weg.textContent = '×';
    weg.setAttribute('aria-label', name + '(x) entfernen');
    zeile.append(label, input, weg);
    const z = { name, zeile, input, kurve: { name, farbe, sichtbar: false } };
    formelfeld(input);
    weg.onclick = () => {
      weitere.splice(weitere.indexOf(z), 1);
      zeile.remove();
      if (letztesFeld === input) letztesFeld = $('fIn');
      kurvenOrdnen();
      zeichnen();
    };
    // in Namensreihenfolge einsortieren (h vor k …)
    const rang = n => WEITERE.findIndex(([m]) => m === n);
    const nach = weitere.findIndex(w => rang(w.name) > rang(name));
    if (nach < 0) { weitere.push(z); $('weitere').appendChild(zeile); }
    else { weitere.splice(nach, 0, z); $('weitere').insertBefore(zeile, weitere[nach + 1].zeile); }
    kurvenOrdnen();
    if (fokus) input.focus();
  }
  $('neueFunktion').onclick = () => weitereDazu('', true);
  for (const [id, fn] of [['tabStart', tabelle], ['tabSchritt', tabelle], ['tanX', () => { tangente(); markieren(); }]])
    $(id).addEventListener('input', () => { fn(); speichern(); });
  for (const id of ['kdVon', 'kdBis'])
    $(id).addEventListener('keydown', e => { if (e.key === 'Enter') { e.preventDefault(); untersuchen(); markieren(); speichern(); e.target.blur(); } });
  for (const id of ['flVon', 'flBis'])
    $(id).addEventListener('keydown', e => {
      if (e.key === 'Enter') { e.preventDefault(); if (!istAn(flAn)) setze(flAn, true); else flaecheRechnen(); speichern(); e.target.blur(); }
    });
  $('kdVon').addEventListener('change', () => { untersuchen(); markieren(); speichern(); });
  $('kdBis').addEventListener('change', () => { untersuchen(); markieren(); speichern(); });
  $('kdSichtbar').onclick = () => {
    $('kdVon').value = Format.dezimal(xMin(), 2);
    $('kdBis').value = Format.dezimal(xMax(), 2);
    untersuchen(); markieren(); speichern();
  };
  $('flRechnen').onclick = () => { if (!istAn(flAn)) setze(flAn, true); else flaecheRechnen(); speichern(); };
  $('flGrenzen').onclick = () => { grenzenAusKurve(); speichern(); };
  $('ablUebernehmen').onclick = () => { if (S.f1) { $('fIn').value = S.f1.toString(); zeichnen(); } };
  $('stammUebernehmen').onclick = () => { if (S.F) { $('fIn').value = S.F.toString(); zeichnen(); } };

  // Tastenleiste: fügt in das zuletzt benutzte Formelfeld ein (ohne die Bildschirmtastatur zu schließen)
  const tasten = [['x', 'x'], ['x²', '^2'], ['^', '^'], ['√', '√('], ['(', '('], [')', ')'], ['π', 'π'], ['e^', 'e^('],
    ['sin', 'sin('], ['cos', 'cos('], ['tan', 'tan('], ['ln', 'ln('], ['|x|', '|'], ['/', '/'], ['·', '·'], ['⌫', null]];
  for (const [beschriftung, text] of tasten) {
    const b = document.createElement('button');
    b.type = 'button';
    b.textContent = beschriftung;
    b.addEventListener('pointerdown', e => e.preventDefault());   // Fokus im Feld lassen
    b.addEventListener('click', () => {
      // aktives Formelfeld, sonst das zuletzt benutzte
      const aktiv = document.activeElement;
      const el = aktiv && aktiv.dataset && aktiv.dataset.formel ? aktiv : letztesFeld;
      const s = el.selectionStart ?? el.value.length, e = el.selectionEnd ?? el.value.length;
      if (text === null) {
        const von = s === e ? Math.max(0, s - 1) : s;
        el.value = el.value.slice(0, von) + el.value.slice(e);
        el.setSelectionRange(von, von);
      } else {
        el.value = el.value.slice(0, s) + text + el.value.slice(e);
        el.setSelectionRange(s + text.length, s + text.length);
      }
      el.dispatchEvent(new Event('input'));
    });
    $('tasten').appendChild(b);
  }

  // Hilfe
  $('hilfeKnopf').onclick = () => $('hilfe').showModal();
  $('hilfeZu').onclick = () => $('hilfe').close();

  // ---------- Speichern im Browser ----------

  const felder = { f: 'fIn', g: 'gIn', tabStart: 'tabStart', tabSchritt: 'tabSchritt', kdVon: 'kdVon', kdBis: 'kdBis', x0: 'tanX', von: 'flVon', bis: 'flBis' };
  const schalterListe = { f1: f1An, f2: f2An, F: FAn, markieren: kdAn, tangente: tanAn, flaeche: flAn };
  let geladen = false;

  function speichern() {
    if (!geladen) return;
    const d = {};
    for (const [k, id] of Object.entries(felder)) d[k] = $(id).value;
    for (const [k, el] of Object.entries(schalterListe)) d[k] = istAn(el);
    d.reiter = reiter.wert;
    d.modus = flModus.wert;
    d.weitere = weitere.map(z => [z.name, z.input.value]);
    try { localStorage.setItem(SPEICHER, JSON.stringify(d)); } catch (e) { }
  }

  function laden() {
    let d = null;
    try { d = JSON.parse(localStorage.getItem(SPEICHER) || 'null'); } catch (e) { }
    if (d) {
      for (const [k, id] of Object.entries(felder)) if (typeof d[k] === 'string') $(id).value = d[k];
      for (const [k, el] of Object.entries(schalterListe)) if (typeof d[k] === 'boolean') setze(el, d[k], true);
      if (d.reiter >= 0 && d.reiter < 3) { reiter.wert = d.reiter; seiten.forEach((s, j) => s.classList.toggle('sichtbar', j === d.reiter)); }
      if (d.modus === 1) { flModus.wert = 1; $('flGrenzen').textContent = '→ äußere Schnittpunkte als Grenzen'; }
      if (Array.isArray(d.weitere))
        for (const w of d.weitere) if (Array.isArray(w) && typeof w[1] === 'string') weitereDazu(w[1], false, w[0]);
    }
    geladen = true;
  }

  laden();
  groesse();
  zeichnen();
})();
