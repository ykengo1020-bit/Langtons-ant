'use strict';
/* ============================================================
   Langton's Ant — infinite board
   盤面は 64×64 のチャンクを必要な分だけ作る方式で、上下左右に無限に広がる。
   ============================================================ */

/* ====================== constants ====================== */
const PAL = ['#f5f5f7','#1d1d1f','#0a84ff','#ff9f0a','#30d158','#bf5af2','#ff375f','#64d2ff','#ffd60a','#ac8e68','#5e5ce6','#66d4cf'];
const PAL_NAMES = ['白','黒','青','橙','緑','紫','赤','水','黄','茶','藍','碧'];
const ANT_COLORS = ['#ff375f','#0a84ff','#30d158','#ff9f0a','#bf5af2','#64d2ff','#ffd60a','#ff6482'];
const DX = [0,1,0,-1], DY = [-1,0,1,0];
const TURN = {R:1, L:3, N:0, U:2};
const hexTo32 = h => { const n = parseInt(h.slice(1),16); return ((255<<24)|((n&255)<<16)|(((n>>8)&255)<<8)|((n>>16)&255))>>>0; };
const PAL32 = PAL.map(hexTo32);
const $ = s => document.querySelector(s);
const $$ = s => [...document.querySelectorAll(s)];
const clamp = (v,a,b) => Math.max(a, Math.min(b, v));
const fmt = n => Math.round(n).toLocaleString('ja-JP');

/* ====================== chunked infinite grid ====================== */
const CS = 64, CSH = 6, CM = 63, CN = CS*CS;
const KOFF = 524288, KMUL = 1048576;
const ckey = (cx, cy) => (cx + KOFF) * KMUL + (cy + KOFF);
const chunks = new Map();
function newChunk(cx, cy){
  const img = new ImageData(CS, CS);
  const c = { cx, cy, d: new Uint8Array(CN), img, b: new Uint32Array(img.data.buffer), cv: null, cctx: null, dirty: true };
  c.b.fill(PAL32[0]);
  chunks.set(ckey(cx, cy), c);
  return c;
}
const peekChunk = (cx, cy) => chunks.get(ckey(cx, cy));
const getChunk = (cx, cy) => chunks.get(ckey(cx, cy)) || newChunk(cx, cy);
function getCell(x, y){ const c = peekChunk(x >> CSH, y >> CSH); return c ? c.d[((y & CM) << CSH) | (x & CM)] : 0; }
function setCell(x, y, v){
  let c = peekChunk(x >> CSH, y >> CSH);
  if (!c){ if (!v) return; c = newChunk(x >> CSH, y >> CSH); }
  const i = ((y & CM) << CSH) | (x & CM);
  c.d[i] = v; c.b[i] = PAL32[v]; c.dirty = true;
}
function rebuildChunk(c){ const d = c.d, b = c.b; for (let i = 0; i < CN; i++) b[i] = PAL32[d[i]]; c.dirty = true; }
function chunkEmpty(c){ const d = c.d; for (let i = 0; i < CN; i++) if (d[i]) return false; return true; }
function clearChunks(){ chunks.clear(); for (const a of ants) a.ch = null; needRender = true; }

/* ====================== state ====================== */
let ants = [];
let rule = 'RL', turn = new Int8Array([1,3]), nStates = 2;
let steps = 0, running = false, playDir = 1;
let jumpN = 1, pendingJump = 0, jumpTotal = 0;
let rewindFloor = 0;   // 編集した時点のステップ。これより前は逆算で戻れない
const canRewind = () => steps > rewindFloor;
const floorMsg = () => rewindFloor > 0 ? '盤面を編集した時点より前には戻れません（⟲で初期配置へ）' : 'これ以上は戻れません（ステップ0）';
let intervalMs = 10, perTick = 1;
let tool = 'brush', brushSize = 1, paintColor = 1, antDir = 0;
let saveWhat = 'now';
let initial = null;
const undoStack = [];
let antColorIdx = 0;
let follow = false;
let advanced = false;
const effJump = () => advanced ? jumpN : 1;
const V = { s: 8, ox: 0, oy: 0 };

const cv = $('#board'), ctx = cv.getContext('2d');
let needRender = true, dpr = 1;

const store = {
  get(k, d){ try{ const v = localStorage.getItem(k); return v == null ? d : JSON.parse(v); }catch(e){ return d; } },
  set(k, v){ try{ localStorage.setItem(k, JSON.stringify(v)); return true; }catch(e){ return false; } }
};

/* ====================== rule ====================== */
function setRule(str, silent){
  let r = String(str).toUpperCase().replace(/[^LRNU]/g, '').slice(0, 12);
  if (r.length < 2){ if (!silent) toast('ルールは2文字以上（L/R/N/U）'); r = rule; }
  rule = r; nStates = r.length;
  turn = new Int8Array([...r].map(c => TURN[c]));
  for (const c of chunks.values()){
    let ch = false; const d = c.d;
    for (let i = 0; i < CN; i++) if (d[i] >= nStates){ d[i] %= nStates; ch = true; }
    if (ch) rebuildChunk(c);
  }
  if (paintColor >= nStates) paintColor = 1;
  $('#inRule').value = rule;
  renderRuleVis(); renderSwatches(); markRuleChips(); needRender = true;
}
function renderRuleVis(){
  const el = $('#ruleVis'); el.innerHTML = '';
  [...rule].forEach((c, i) => {
    const t = document.createElement('i');
    t.textContent = c; t.style.background = PAL[i];
    t.style.color = (i === 0 || i === 8 || i === 7) ? '#1d1d1f' : '#fff';
    t.title = `${PAL_NAMES[i]}のマス → ${({L:'左折',R:'右折',N:'直進',U:'Uターン'})[c]}`;
    el.appendChild(t);
  });
}
function renderSwatches(){
  const el = $('#swatches'); el.innerHTML = '';
  for (let i = 0; i < nStates; i++){
    const b = document.createElement('button');
    b.className = 'swatch' + (i === paintColor ? ' on' : '');
    b.style.background = PAL[i];
    b.innerHTML = `<span>${PAL_NAMES[i]}</span>`;
    b.title = `${PAL_NAMES[i]}で塗る` + (i < 10 ? `（${i === 9 ? 0 : i+1}キー）` : '');
    b.onclick = () => { paintColor = i; renderSwatches(); if (tool !== 'brush' && tool !== 'rect') setTool('brush'); };
    el.appendChild(b);
  }
}
const RULE_CHIPS = ['RL','RLR','LLRR','RRLL','LRRRRRLLR','RRLLLRLLLRRR','LLRRRLRLRLLR','RRLRLLRLRR'];
function markRuleChips(){ $$('#ruleChips .chip').forEach(c => c.classList.toggle('on', c.dataset.r === rule)); }

/* ====================== ants ====================== */
function makeAnt(x, y, d){
  if (d === undefined) d = antDir === 4 ? (Math.random()*4)|0 : antDir;
  return { x, y, d, c: (antColorIdx++) % ANT_COLORS.length, ch: null };
}
function antAt(x, y){ for (let i = ants.length-1; i >= 0; i--) if (ants[i].x === x && ants[i].y === y) return i; return -1; }

/* ====================== simulation ====================== */
let statSteps = 0;
function stepMany(count, deadline){
  let done = 0;
  const t = turn, n = nStates, P = PAL32;
  while (done < count && ants.length){
    const chunk = Math.min(count - done, 256);
    const A = ants, L = A.length;
    for (let c = 0; c < chunk; c++){
      for (let k = 0; k < L; k++){
        const a = A[k];
        let ch = a.ch;
        if (!ch) ch = a.ch = getChunk(a.x >> CSH, a.y >> CSH);
        const i = ((a.y & CM) << CSH) | (a.x & CM);
        const s = ch.d[i];
        const d = (a.d + t[s]) & 3; a.d = d;
        const ns = s + 1 === n ? 0 : s + 1;
        ch.d[i] = ns; ch.b[i] = P[ns]; ch.dirty = true;
        const nx = a.x + DX[d], ny = a.y + DY[d];
        if ((nx >> CSH) !== (a.x >> CSH) || (ny >> CSH) !== (a.y >> CSH)) a.ch = null;
        a.x = nx; a.y = ny;
      }
    }
    done += chunk;
    if (performance.now() > deadline) break;
  }
  if (done){ steps += done; statSteps += done; needRender = true; }
  return done;
}
// 逆算：最後に動いたアリから順に1手ずつ戻す（ルールが可逆なので記録なしで正確に戻せる）
function unstepMany(count, deadline){
  count = Math.min(count, steps - rewindFloor);
  let done = 0;
  const t = turn, n = nStates, P = PAL32;
  while (done < count && ants.length){
    const chunk = Math.min(count - done, 256);
    const A = ants, L = A.length;
    for (let c = 0; c < chunk; c++){
      for (let k = L - 1; k >= 0; k--){
        const a = A[k];
        const x = a.x - DX[a.d], y = a.y - DY[a.d];
        let ch = a.ch;
        if (!ch || (x >> CSH) !== ch.cx || (y >> CSH) !== ch.cy) ch = getChunk(x >> CSH, y >> CSH);
        a.ch = ch; a.x = x; a.y = y;
        const i = ((y & CM) << CSH) | (x & CM);
        const ns = ch.d[i], s = ns === 0 ? n - 1 : ns - 1;
        ch.d[i] = s; ch.b[i] = P[s]; ch.dirty = true;
        a.d = (a.d - t[s]) & 3;
      }
    }
    done += chunk;
    if (performance.now() > deadline) break;
  }
  if (done){ steps -= done; statSteps += done; needRender = true; }
  return done;
}
function cloneAnts(list){ return list.map(a => ({ x:a.x, y:a.y, d:a.d, c:a.c, ch:null })); }
function snapshot(){
  const cs = [];
  for (const c of chunks.values()) cs.push([c.cx, c.cy, c.d.slice()]);
  return { cs, ants: cloneAnts(ants), rule, steps, floor: rewindFloor };
}
function restore(s){
  chunks.clear();
  for (const [cx, cy, d] of s.cs){ const c = newChunk(cx, cy); c.d.set(d); rebuildChunk(c); }
  ants = cloneAnts(s.ants);
  if (s.rule && s.rule !== rule) setRule(s.rule, true);
  if (s.steps !== undefined){ steps = s.steps; rewindFloor = s.floor || 0; }
  needRender = true; updateStats();
}
function ensureInitial(){ if (steps === 0) initial = snapshot(); }
function play(dir = 1){
  if (!ants.length){ toast('まずアリを置いてください（Aキー）'); return; }
  if (dir < 0 && !canRewind()){ toast(floorMsg()); return; }
  cancelJump();
  if (dir > 0) ensureInitial();
  playDir = dir; running = true; acc = intervalMs; updatePlayBtn();
}
function pause(){ running = false; updatePlayBtn(); }
function togglePlay(){
  if (pendingJump){ cancelJump(); toast('中断しました'); return; }
  running && playDir > 0 ? pause() : play(1);
}
function toggleReverse(){ running && playDir < 0 ? pause() : play(-1); }
function cancelJump(){ if (pendingJump){ pendingJump = 0; updateStats(); updatePlayBtn(); } }
function setJumpN(v, from){
  jumpN = clamp(Math.round(+v || 1), 1, 1e12);
  if (from !== 'a') $('#inJump').value = jumpN;
  if (from !== 'b') $('#inJump2').value = jumpN;
  $$('#jumpChips .chip').forEach(c => c.classList.toggle('on', +c.dataset.j === jumpN));
  store.set('langton.jump', jumpN);
}
function jumpBy(n){
  if (!ants.length){ toast('アリがいません'); return; }
  pause();
  if (n > 0) ensureInitial();
  if (n < 0){
    if (!canRewind()){ toast(floorMsg()); return; }
    if (-n > steps - rewindFloor) n = -(steps - rewindFloor);
  }
  pendingJump = n; jumpTotal = Math.abs(n); updatePlayBtn();
  runJump(performance.now() + (jumpTotal > 200000 ? 30 : 1e9));
}
function runJump(deadline){
  if (!pendingJump) return;
  if (pendingJump > 0) pendingJump -= stepMany(pendingJump, deadline);
  else pendingJump += unstepMany(-pendingJump, deadline);
  if (pendingJump < 0 && !canRewind()) pendingJump = 0;
  if (pendingJump){
    const pct = Math.floor((1 - Math.abs(pendingJump) / jumpTotal) * 100);
    toast(`${jumpTotal > 0 && pendingJump < 0 ? '巻き戻し中' : '早送り中'}… ${pct}%`);
  } else { if (jumpTotal > 200000) toast('完了しました'); updatePlayBtn(); }
  updateStats();
}
function stepOnce(){ jumpBy(jumpN); }
function resetToInitial(){
  pause();
  cancelJump();
  if (initial){ restore(initial); steps = 0; rewindFloor = 0; toast('初期配置に戻しました'); }
  else if (steps){ steps = 0; rewindFloor = 0; toast('ステップを0にしました'); }
  else toast('まだ再生していません');
  updateStats();
}
function newBoardState(){ steps = 0; rewindFloor = 0; initial = null; pendingJump = 0; pause(); updateStats(); }

/* ====================== undo ====================== */
function pushUndo(){
  undoStack.push(snapshot());
  rewindFloor = steps;
  const limit = chunks.size > 3000 ? 5 : chunks.size > 800 ? 12 : 30;
  while (undoStack.length > limit) undoStack.shift();
}
function undo(){
  const s = undoStack.pop();
  if (!s){ toast('これ以上戻せません'); return; }
  restore(s);
}

/* ====================== view ====================== */
function resizeCanvas(){
  dpr = Math.min(window.devicePixelRatio || 1, 2);
  cv.width = Math.round(innerWidth*dpr); cv.height = Math.round(innerHeight*dpr);
  needRender = true;
}
function viewArea(){
  const mobile = innerWidth <= 860;
  const panelHidden = document.body.classList.contains('panel-hidden');
  const l = mobile ? 8 : 92, t = mobile ? 72 : 92;
  const r = mobile ? 8 : (panelHidden ? 16 : 372);
  const b = mobile ? 76 : 72;
  return { x: l, y: t, w: Math.max(50, innerWidth - l - r), h: Math.max(50, innerHeight - t - b) };
}
function fitBox(x0, y0, x1, y1){
  const a = viewArea();
  const bw = x1 - x0 + 1, bh = y1 - y0 + 1;
  const s = clamp(Math.min(a.w / bw, a.h / bh), 0.003, 40);
  V.s = s; V.ox = a.x + a.w/2 - (x0 + bw/2)*s; V.oy = a.y + a.h/2 - (y0 + bh/2)*s;
  needRender = true; updateZoomLabel();
}
function contentBox(){
  let x0 = Infinity, y0 = Infinity, x1 = -Infinity, y1 = -Infinity;
  const coarse = chunks.size > 300;
  for (const c of chunks.values()){
    if (chunkEmpty(c)) continue;
    if (coarse){
      x0 = Math.min(x0, c.cx*CS); y0 = Math.min(y0, c.cy*CS); x1 = Math.max(x1, c.cx*CS + CS - 1); y1 = Math.max(y1, c.cy*CS + CS - 1);
      continue;
    }
    const d = c.d;
    for (let y = 0; y < CS; y++) for (let x = 0; x < CS; x++) if (d[(y << CSH) | x]){
      const gx = c.cx*CS + x, gy = c.cy*CS + y;
      if (gx < x0) x0 = gx; if (gx > x1) x1 = gx; if (gy < y0) y0 = gy; if (gy > y1) y1 = gy;
    }
  }
  for (const a of ants){ if (a.x < x0) x0 = a.x; if (a.x > x1) x1 = a.x; if (a.y < y0) y0 = a.y; if (a.y > y1) y1 = a.y; }
  return x0 === Infinity ? null : { x0, y0, x1, y1 };
}
function fit(){
  const b = contentBox();
  if (!b) fitBox(-40, -40, 40, 40);
  else { const pad = Math.max(8, Math.round(Math.max(b.x1-b.x0, b.y1-b.y0) * .08)); fitBox(b.x0 - pad, b.y0 - pad, b.x1 + pad, b.y1 + pad); }
}
function zoomAt(px, py, factor){
  const ns = clamp(V.s * factor, 0.003, 80);
  const cx = (px - V.ox) / V.s, cy = (py - V.oy) / V.s;
  V.s = ns; V.ox = px - cx*ns; V.oy = py - cy*ns;
  needRender = true; updateZoomLabel();
}
function updateZoomLabel(){ $('#zLabel').textContent = '×' + (V.s >= 10 ? Math.round(V.s) : V.s >= 1 ? V.s.toFixed(1) : V.s >= .1 ? V.s.toFixed(2) : V.s.toFixed(3)); }
const toCell = (px, py) => [Math.floor((px - V.ox)/V.s), Math.floor((py - V.oy)/V.s)];
function visibleCells(){
  return { x0: Math.floor(-V.ox / V.s), y0: Math.floor(-V.oy / V.s), x1: Math.ceil((innerWidth - V.ox) / V.s) - 1, y1: Math.ceil((innerHeight - V.oy) / V.s) - 1 };
}
function setFollow(on){
  follow = on;
  $('#zFollow').classList.toggle('on', on); $('#btnFollowM').classList.toggle('on', on);
  if (on && !ants.length){ toast('追いかけるアリがいません'); }
  else if (on) toast('アリを追いかけます（ドラッグで解除）');
}
function followStep(){
  if (!follow || !ants.length) return;
  let sx = 0, sy = 0; for (const a of ants){ sx += a.x; sy += a.y; }
  const cx = sx / ants.length + .5, cy = sy / ants.length + .5;
  const a = viewArea();
  const tx = a.x + a.w/2 - cx*V.s, ty = a.y + a.h/2 - cy*V.s;
  const dx = tx - V.ox, dy = ty - V.oy;
  if (Math.abs(dx) < .3 && Math.abs(dy) < .3) return;
  V.ox += dx * .15; V.oy += dy * .15; needRender = true;
}

/* ====================== render ====================== */
let hover = null, rectPreview = null;
const ACCENT = () => getComputedStyle(document.documentElement).getPropertyValue('--accent').trim() || '#0a84ff';
function render(){
  const w = innerWidth, h = innerHeight, s = V.s;
  ctx.setTransform(dpr,0,0,dpr,0,0);
  ctx.imageSmoothingEnabled = s < 1;
  if (s < 1) ctx.imageSmoothingQuality = 'high';
  ctx.fillStyle = PAL[0]; ctx.fillRect(0, 0, w, h);

  const vc = visibleCells();
  const kx0 = vc.x0 >> CSH, ky0 = vc.y0 >> CSH, kx1 = vc.x1 >> CSH, ky1 = vc.y1 >> CSH;
  const drawChunk = c => {
    if (c.dirty){
      if (!c.cv){ c.cv = document.createElement('canvas'); c.cv.width = c.cv.height = CS; c.cctx = c.cv.getContext('2d'); }
      c.cctx.putImageData(c.img, 0, 0); c.dirty = false;
    }
    const px0 = Math.round(V.ox + c.cx*CS*s), py0 = Math.round(V.oy + c.cy*CS*s);
    const px1 = Math.round(V.ox + (c.cx+1)*CS*s), py1 = Math.round(V.oy + (c.cy+1)*CS*s);
    ctx.drawImage(c.cv, px0, py0, px1 - px0, py1 - py0);
  };
  if ((kx1 - kx0 + 1) * (ky1 - ky0 + 1) <= chunks.size){
    for (let ky = ky0; ky <= ky1; ky++) for (let kx = kx0; kx <= kx1; kx++){ const c = peekChunk(kx, ky); if (c) drawChunk(c); }
  } else {
    for (const c of chunks.values()) if (c.cx >= kx0 && c.cx <= kx1 && c.cy >= ky0 && c.cy <= ky1) drawChunk(c);
  }

  // grid lines
  if (s >= 9){
    ctx.strokeStyle = `rgba(128,128,140,${Math.min(.35, (s-9)/30 + .12)})`; ctx.lineWidth = 1;
    ctx.beginPath();
    for (let x = vc.x0; x <= vc.x1 + 1; x++){ const px = Math.round(V.ox + x*s) + .5; ctx.moveTo(px, 0); ctx.lineTo(px, h); }
    for (let y = vc.y0; y <= vc.y1 + 1; y++){ const py = Math.round(V.oy + y*s) + .5; ctx.moveTo(0, py); ctx.lineTo(w, py); }
    ctx.stroke();
  }
  // origin marker (faint) when zoomed in & board empty-ish
  // ants
  const big = s >= 6;
  let drawn = 0;
  for (let k = 0; k < ants.length && drawn < 20000; k++){
    const a = ants[k];
    if (a.x < vc.x0-1 || a.x > vc.x1+1 || a.y < vc.y0-1 || a.y > vc.y1+1) continue;
    drawn++;
    const cx = V.ox + (a.x + .5)*s, cy = V.oy + (a.y + .5)*s;
    ctx.fillStyle = ANT_COLORS[a.c];
    if (big){
      const r = Math.max(s*.46, 5);
      ctx.save(); ctx.translate(cx, cy); ctx.rotate(a.d * Math.PI/2);
      ctx.beginPath(); ctx.moveTo(0, -r); ctx.lineTo(r*.82, r*.72); ctx.lineTo(0, r*.38); ctx.lineTo(-r*.82, r*.72); ctx.closePath();
      ctx.lineWidth = Math.max(1.2, s*.07); ctx.strokeStyle = '#fff'; ctx.lineJoin = 'round';
      ctx.stroke(); ctx.fill(); ctx.restore();
    } else {
      const r = Math.max(2.4, s*.9);
      ctx.beginPath(); ctx.arc(cx, cy, r, 0, Math.PI*2); ctx.fill();
      ctx.lineWidth = 1; ctx.strokeStyle = 'rgba(255,255,255,.9)'; ctx.stroke();
    }
  }
  // off-screen ant indicators (edge arrows) so ants never get "lost" on the infinite board
  if (ants.length && ants.length <= 64){
    const a0 = viewArea(), mx = a0.x + a0.w/2, my = a0.y + a0.h/2;
    for (const a of ants){
      const ax = V.ox + (a.x + .5)*s, ay = V.oy + (a.y + .5)*s;
      if (ax >= a0.x && ax <= a0.x + a0.w && ay >= a0.y && ay <= a0.y + a0.h) continue;
      const dx = ax - mx, dy = ay - my;
      const k = Math.min((a0.w/2 - 14) / Math.abs(dx || 1e-9), (a0.h/2 - 14) / Math.abs(dy || 1e-9));
      const ex = mx + dx*k, ey = my + dy*k, ang = Math.atan2(dy, dx);
      ctx.save(); ctx.translate(ex, ey); ctx.rotate(ang);
      ctx.fillStyle = ANT_COLORS[a.c]; ctx.strokeStyle = '#fff'; ctx.lineWidth = 2;
      ctx.beginPath(); ctx.moveTo(9, 0); ctx.lineTo(-7, -7); ctx.lineTo(-3, 0); ctx.lineTo(-7, 7); ctx.closePath();
      ctx.stroke(); ctx.fill(); ctx.restore();
    }
  }
  // rect preview
  if (rectPreview){
    const {x0:a, y0:b, x1:c, y1:d, val} = rectPreview;
    const rx = Math.min(a,c), ry = Math.min(b,d), rw = Math.abs(c-a)+1, rh = Math.abs(d-b)+1;
    ctx.fillStyle = PAL[val] + '99'; ctx.fillRect(V.ox + rx*s, V.oy + ry*s, rw*s, rh*s);
    ctx.strokeStyle = ACCENT();
    ctx.lineWidth = 1.5; ctx.setLineDash([5,4]); ctx.strokeRect(V.ox + rx*s + .5, V.oy + ry*s + .5, rw*s - 1, rh*s - 1); ctx.setLineDash([]);
    ctx.font = '600 12px -apple-system, sans-serif'; ctx.fillStyle = '#0a84ff';
    ctx.fillText(`${rw} × ${rh}`, V.ox + rx*s, V.oy + ry*s - 6);
  }
  // hover cursor
  if (hover && !rectPreview && (tool === 'brush' || tool === 'ant' || tool === 'rect')){
    const [hx, hy] = hover;
    ctx.lineWidth = 1.5; ctx.strokeStyle = 'rgba(10,132,255,.9)';
    if (tool === 'brush' && brushSize > 1){
      const r = (brushSize-1)/2;
      ctx.beginPath(); ctx.arc(V.ox + (hx+.5)*s, V.oy + (hy+.5)*s, (r+.5)*s, 0, Math.PI*2); ctx.stroke();
    } else ctx.strokeRect(V.ox + hx*s, V.oy + hy*s, Math.max(s,2), Math.max(s,2));
  }
}

/* ====================== painting ====================== */
let brushOffsets = [[0,0]];
function buildBrush(){
  brushOffsets = [];
  const r = (brushSize-1)/2, R = Math.ceil(r);
  for (let y = -R; y <= R; y++) for (let x = -R; x <= R; x++) if (x*x + y*y <= r*r + r*.8 + .01) brushOffsets.push([x,y]);
  if (!brushOffsets.length) brushOffsets = [[0,0]];
}
function stamp(x, y, v){ for (const [ox, oy] of brushOffsets) setCell(x+ox, y+oy, v); }
function line(x0, y0, x1, y1, v){
  let dx = Math.abs(x1-x0), dy = -Math.abs(y1-y0), sx = x0<x1?1:-1, sy = y0<y1?1:-1, err = dx+dy;
  for (let guard = 0; guard < 200000; guard++){
    stamp(x0, y0, v);
    if (x0 === x1 && y0 === y1) break;
    const e2 = 2*err;
    if (e2 >= dy){ err += dy; x0 += sx; }
    if (e2 <= dx){ err += dx; y0 += sy; }
  }
  needRender = true;
}
const MAX_AREA = 4_000_000;
function fillRect(a, b, c, d, v){
  const rx = Math.min(a,c), ry = Math.min(b,d), ex = Math.max(a,c), ey = Math.max(b,d);
  if ((ex-rx+1)*(ey-ry+1) > MAX_AREA){ toast('範囲が広すぎます。ズームインしてください'); return false; }
  for (let y = ry; y <= ey; y++) for (let x = rx; x <= ex; x++) setCell(x, y, v);
  needRender = true; return true;
}
function antClick(x, y, remove){
  const i = antAt(x, y);
  if (i < 0 && remove) return;
  pushUndo();
  if (i >= 0){ if (remove) ants.splice(i, 1); else ants[i].d = (ants[i].d + 1) & 3; }
  else ants.push(makeAnt(x, y));
  needRender = true; updateStats();
}

/* ====================== pointer input ====================== */
const pointers = new Map();
let drag = null, spaceDown = false, spaceUsedForPan = false, longPress = null;
function pos(e){ const r = cv.getBoundingClientRect(); return { x: e.clientX - r.left, y: e.clientY - r.top }; }
cv.addEventListener('contextmenu', e => e.preventDefault());
cv.addEventListener('pointerdown', e => {
  cv.setPointerCapture(e.pointerId);
  if (spaceDown) spaceUsedForPan = true;
  const p = pos(e); pointers.set(e.pointerId, p);
  clearTimeout(longPress);
  if (pointers.size === 2){
    if (drag && drag.type === 'paint' && drag.undoPushed){ const s = undoStack.pop(); if (s) restore(s); }
    rectPreview = null;
    const [a, b] = [...pointers.values()];
    drag = { type:'pinch', d0: Math.hypot(a.x-b.x, a.y-b.y) || 1, mx: (a.x+b.x)/2, my: (a.y+b.y)/2, s0: V.s, ox0: V.ox, oy0: V.oy };
    if (follow) setFollow(false);
    return;
  }
  if (pointers.size > 2) return;
  const isPan = tool === 'hand' || e.button === 1 || spaceDown;
  if (isPan){ drag = { type:'pan', sx:p.x, sy:p.y, ox:V.ox, oy:V.oy }; cv.classList.add('dragging'); if (follow) setFollow(false); return; }
  const [cx, cy] = toCell(p.x, p.y);
  const alt = e.button === 2;
  if (tool === 'brush'){
    pushUndo();
    const v = alt ? 0 : paintColor;
    stamp(cx, cy, v); needRender = true;
    drag = { type:'paint', lx:cx, ly:cy, v, undoPushed:true };
  } else if (tool === 'rect'){
    rectPreview = { x0:cx, y0:cy, x1:cx, y1:cy, val: alt ? 0 : paintColor };
    drag = { type:'rect' }; needRender = true;
  } else if (tool === 'ant'){
    if (e.pointerType === 'touch'){
      drag = { type:'antTap', cx, cy, sx:p.x, sy:p.y };
      longPress = setTimeout(() => { if (drag && drag.type === 'antTap'){ antClick(drag.cx, drag.cy, true); drag = null; if (navigator.vibrate) navigator.vibrate(10); } }, 450);
    } else antClick(cx, cy, alt);
  }
});
cv.addEventListener('pointermove', e => {
  const p = pos(e);
  if (pointers.has(e.pointerId)) pointers.set(e.pointerId, p);
  const c = toCell(p.x, p.y);
  if (!hover || hover[0] !== c[0] || hover[1] !== c[1]){ hover = c; needRender = true; }
  if (!drag) return;
  if (drag.type === 'pinch' && pointers.size >= 2){
    const [a, b] = [...pointers.values()];
    const d = Math.hypot(a.x-b.x, a.y-b.y) || 1, mx = (a.x+b.x)/2, my = (a.y+b.y)/2;
    const ns = clamp(drag.s0 * d / drag.d0, 0.003, 80);
    const cx = (drag.mx - drag.ox0)/drag.s0, cy = (drag.my - drag.oy0)/drag.s0;
    V.s = ns; V.ox = mx - cx*ns; V.oy = my - cy*ns; needRender = true; updateZoomLabel();
  } else if (drag.type === 'pan'){
    V.ox = drag.ox + p.x - drag.sx; V.oy = drag.oy + p.y - drag.sy; needRender = true;
  } else if (drag.type === 'paint'){
    if (c[0] !== drag.lx || c[1] !== drag.ly){ line(drag.lx, drag.ly, c[0], c[1], drag.v); drag.lx = c[0]; drag.ly = c[1]; }
  } else if (drag.type === 'rect'){
    rectPreview.x1 = c[0]; rectPreview.y1 = c[1]; needRender = true;
  } else if (drag.type === 'antTap'){
    if (Math.hypot(p.x-drag.sx, p.y-drag.sy) > 10){ clearTimeout(longPress); drag = null; }
  }
});
function endPointer(e){
  pointers.delete(e.pointerId);
  clearTimeout(longPress);
  if (!drag) return;
  if (drag.type === 'rect' && rectPreview){
    pushUndo();
    if (!fillRect(rectPreview.x0, rectPreview.y0, rectPreview.x1, rectPreview.y1, rectPreview.val)) undoStack.pop();
    rectPreview = null;
  } else if (drag.type === 'antTap' && e.type === 'pointerup'){
    antClick(drag.cx, drag.cy, false);
  }
  if (drag.type === 'pinch' && pointers.size === 1){
    const [p] = [...pointers.values()];
    drag = { type:'pan', sx:p.x, sy:p.y, ox:V.ox, oy:V.oy }; return;
  }
  if (pointers.size === 0){ drag = null; cv.classList.remove('dragging'); }
  needRender = true;
}
cv.addEventListener('pointerup', endPointer);
cv.addEventListener('pointercancel', endPointer);
cv.addEventListener('pointerleave', () => { if (!drag){ hover = null; needRender = true; } });
cv.addEventListener('wheel', e => {
  e.preventDefault();
  const p = pos(e);
  if (e.shiftKey){
    V.ox -= e.deltaX || e.deltaY; V.oy -= e.deltaX ? e.deltaY : 0; needRender = true;
    if (follow) setFollow(false);
  } else {
    const dy = e.deltaMode === 1 ? e.deltaY * 30 : e.deltaY;
    zoomAt(p.x, p.y, Math.exp(-clamp(dy, -200, 200) * (e.ctrlKey ? 0.01 : 0.0018)));
  }
}, { passive:false });

/* ====================== tools & UI ====================== */
const HINTS = {
  hand: '<b>移動</b>　ドラッグで移動・ホイールでズーム',
  brush: '<b>ブラシ</b>　左で塗る・右で白・Space+ドラッグで移動',
  rect: '<b>四角形</b>　ドラッグで塗りつぶし・右で白',
  ant: '<b>アリ</b>　クリックで配置・再クリックで回転・右クリックで削除'
};
function setTool(t){
  tool = t;
  $$('.tool[data-tool]').forEach(b => b.classList.toggle('active', b.dataset.tool === t));
  cv.className = 'tool-' + t;
  $('#hint').innerHTML = HINTS[t];
  needRender = true;
}
$$('.tool[data-tool]').forEach(b => b.onclick = () => setTool(b.dataset.tool));
$('#btnUndo').onclick = undo;
$('#btnFitM').onclick = fit;
$('#zIn').onclick = () => zoomAt(innerWidth/2, innerHeight/2, 1.5);
$('#zOut').onclick = () => zoomAt(innerWidth/2, innerHeight/2, 1/1.5);
$('#zFit').onclick = fit;
$('#zFollow').onclick = () => setFollow(!follow);
$('#btnFollowM').onclick = () => setFollow(!follow);

const ICON_PLAY = '<svg viewBox="0 0 24 24" fill="currentColor"><path d="M8 5.2v13.6c0 .9 1 1.4 1.7.9l10-6.8c.6-.4.6-1.3 0-1.7l-10-6.8C9 4 8 4.4 8 5.2z"/></svg>';
const ICON_PAUSE = '<svg viewBox="0 0 24 24" fill="currentColor"><rect x="6" y="4.5" width="4.2" height="15" rx="1.4"/><rect x="13.8" y="4.5" width="4.2" height="15" rx="1.4"/></svg>';
function updatePlayBtn(){
  $('#btnPlay').innerHTML = (running && playDir > 0) || pendingJump ? ICON_PAUSE : ICON_PLAY;
  $('#btnRev').classList.toggle('on', running && playDir < 0);
  $('#btnRev').innerHTML = running && playDir < 0 ? ICON_PAUSE : ICON_REV;
}
const ICON_REV = '<svg viewBox="0 0 24 24" fill="currentColor"><path d="M16 5.2v13.6c0 .9-1 1.4-1.7.9l-10-6.8c-.6-.4-.6-1.3 0-1.7l10-6.8c.7-.5 1.7 0 1.7.8z"/></svg>';
$('#btnPlay').onclick = togglePlay;
$('#btnRev').onclick = toggleReverse;
$('#btnStep').onclick = () => jumpBy(effJump());
$('#btnBack').onclick = () => jumpBy(-effJump());
$('#inJump').addEventListener('input', e => { if (e.target.value !== '') setJumpN(e.target.value, 'a'); });
$('#inJump').addEventListener('change', e => setJumpN(e.target.value));
$('#inJump2').addEventListener('input', e => { if (e.target.value !== '') setJumpN(e.target.value, 'b'); });
$('#inJump2').addEventListener('change', e => setJumpN(e.target.value));
for (const id of ['#inJump', '#inJump2']) $(id).addEventListener('keydown', e => { if (e.key === 'Enter') e.target.blur(); });
$$('#jumpChips .chip').forEach(c => c.onclick = () => setJumpN(+c.dataset.j));
$('#btnReset').onclick = resetToInitial;

function togglePanel(force){
  const hidden = force !== undefined ? !force : !document.body.classList.contains('panel-hidden');
  document.body.classList.toggle('panel-hidden', hidden);
}
$('#btnPanel').onclick = () => togglePanel();
$('#btnPanelClose').onclick = () => togglePanel(false);

/* --- speed --- */
const msFromPos = p => p <= 0 ? 0 : +(Math.pow(10, -2 + (p/1000)*5)).toPrecision(3);
const posFromMs = ms => ms <= 0 ? 0 : clamp(Math.round((Math.log10(ms) + 2) / 5 * 1000), 1, 1000);
const perFromPos = p => Math.max(1, Math.round(Math.pow(10, (p/1000)*5)));
const posFromPer = n => clamp(Math.round(Math.log10(Math.max(1,n)) / 5 * 1000), 0, 1000);
function setRangeFill(r){ r.style.setProperty('--p', ((r.value - r.min) / (r.max - r.min) * 100) + '%'); }
function setIntervalMs(ms, from){
  ms = Math.max(0, +ms || 0); intervalMs = ms;
  if (from !== 'range') $('#rgMs').value = posFromMs(ms);
  if (from !== 'input') $('#inMs').value = ms;
  setRangeFill($('#rgMs'));
  $$('#msChips .chip').forEach(c => c.classList.toggle('on', +c.dataset.ms === ms));
  if (from !== 'easy') $('#rgEasy').value = msToEasy(ms);
  setRangeFill($('#rgEasy')); updateEasyLabel();
  updateSpeedNote(); store.set('langton.speed', { ms:intervalMs, per:perTick });
}
function setPerTick(n, from){
  n = clamp(Math.round(+n || 1), 1, 10000000); perTick = n;
  if (from !== 'range') $('#rgPer').value = posFromPer(n);
  if (from !== 'input') $('#inPer').value = n;
  setRangeFill($('#rgPer')); updateEasyLabel();
  updateSpeedNote(); store.set('langton.speed', { ms:intervalMs, per:perTick });
}
function updateSpeedNote(){
  const el = $('#speedNote');
  if (intervalMs <= 0) el.innerHTML = '<b>最速モード</b>：1フレームに処理できるだけ進めます。';
  else {
    const sps = perTick * 1000 / intervalMs;
    el.innerHTML = `目標 <b>${sps >= 1 ? fmt(sps) : sps.toFixed(2)} ステップ/秒</b>（${intervalMs}ms ごとに ${fmt(perTick)} 歩）。上限はPCの性能次第です。`;
  }
}
const easyToMs = v => v >= 100 ? 0 : +(Math.pow(10, 3 - v/100*4)).toPrecision(2);
const msToEasy = ms => ms <= 0 ? 100 : clamp(Math.round((3 - Math.log10(ms)) / 4 * 100), 0, 99);
function updateEasyLabel(){
  const el = $('#easyLbl'); if (!el) return;
  if (intervalMs <= 0) el.textContent = '最速';
  else { const sps = perTick * 1000 / intervalMs; el.textContent = `約 ${sps >= 10 ? fmt(sps) : sps.toFixed(1)} 歩/秒`; }
}
$('#rgEasy').oninput = e => { if (perTick !== 1) setPerTick(1); setIntervalMs(easyToMs(+e.target.value), 'easy'); };
$('#rgMs').oninput = e => setIntervalMs(msFromPos(+e.target.value), 'range');
$('#inMs').oninput = e => { if (e.target.value !== '') setIntervalMs(e.target.value, 'input'); };
$('#inMs').onchange = e => setIntervalMs(e.target.value);
$('#rgPer').oninput = e => setPerTick(perFromPos(+e.target.value), 'range');
$('#inPer').oninput = e => { if (e.target.value !== '') setPerTick(e.target.value, 'input'); };
$('#inPer').onchange = e => setPerTick(e.target.value);
$$('#msChips .chip').forEach(c => c.onclick = () => setIntervalMs(+c.dataset.ms));

/* --- beginner / advanced --- */
function setAdvanced(on, silent){
  advanced = !!on;
  document.body.classList.toggle('advanced', advanced);
  $('#advToggle').checked = advanced;
  $('#modeDesc').textContent = advanced ? 'すべての機能を表示しています' : 'オンにするとルール変更・手数指定・逆再生・細かい速度設定などが使えます';
  $('#btnBack').title = advanced ? '指定した手数だけ巻き戻す (←)' : '1手戻る (←)';
  $('#btnStep').title = advanced ? '指定した手数だけ進める (→)' : '1手進む (→)';
  if (!advanced){
    if (tool === 'rect') setTool('brush');
    if (running && playDir < 0) pause();
  }
  store.set('langton.advanced', advanced);
  if (!silent) toast(advanced ? '上級者モード：オン' : '上級者モード：オフ');
}
$('#advToggle').onchange = e => setAdvanced(e.target.checked);

/* --- ants --- */
function setAntDir(d){ antDir = d; $$('#dirSeg button').forEach(b => b.classList.toggle('on', +b.dataset.d === d)); }
$$('#dirSeg button').forEach(b => b.onclick = () => setAntDir(+b.dataset.d));
$('#btnAddAnts').onclick = () => {
  const n = clamp(parseInt($('#inAntN').value) || 1, 1, 100000);
  const vc = visibleCells();
  pushUndo();
  for (let i = 0; i < n; i++) ants.push(makeAnt(vc.x0 + Math.floor(Math.random()*(vc.x1 - vc.x0 + 1)), vc.y0 + Math.floor(Math.random()*(vc.y1 - vc.y0 + 1))));
  needRender = true; updateStats(); toast(`画面内に${fmt(n)}匹追加しました`);
};
$('#btnCenterAnt').onclick = () => {
  const a = viewArea(); const [x, y] = toCell(a.x + a.w/2, a.y + a.h/2);
  pushUndo(); ants.push(makeAnt(x, y)); needRender = true; updateStats();
};
$('#btnClearAnts').onclick = () => { if (!ants.length) return; pushUndo(); ants = []; pause(); setFollow(false); needRender = true; updateStats(); };

/* --- paint --- */
function setBrush(n, from){
  brushSize = clamp(Math.round(+n || 1), 1, 200);
  if (from !== 'range') $('#rgBrush').value = Math.min(brushSize, 50);
  if (from !== 'input') $('#inBrush').value = brushSize;
  setRangeFill($('#rgBrush')); buildBrush(); needRender = true;
}
$('#rgBrush').oninput = e => setBrush(e.target.value, 'range');
$('#inBrush').oninput = e => { if (e.target.value !== '') setBrush(e.target.value, 'input'); };
$('#inBrush').onchange = e => setBrush(e.target.value);
function forVisible(fn){
  const vc = visibleCells();
  if ((vc.x1-vc.x0+1)*(vc.y1-vc.y0+1) > MAX_AREA){ toast('範囲が広すぎます。ズームインしてください'); return false; }
  pushUndo();
  for (let y = vc.y0; y <= vc.y1; y++) for (let x = vc.x0; x <= vc.x1; x++) fn(x, y);
  needRender = true; return true;
}
$('#btnClearBoard').onclick = () => { pushUndo(); clearChunks(); newBoardState(); toast('盤面を消しました'); };
$('#btnFillBlack').onclick = () => forVisible((x, y) => setCell(x, y, 1));
$('#btnInvert').onclick = () => forVisible((x, y) => { const v = getCell(x, y); if (v <= 1) setCell(x, y, 1 - v); });
$('#rgNoise').oninput = e => { $('#noiseLbl').textContent = e.target.value + '%'; setRangeFill(e.target); };
function noise(center){
  const p = +$('#rgNoise').value / 100;
  if (!center){ forVisible((x, y) => setCell(x, y, Math.random() < p ? 1 : 0)); return; }
  pushUndo();
  const a = viewArea(); const [cx, cy] = toCell(a.x + a.w/2, a.y + a.h/2);
  const vc = visibleCells();
  const sz = clamp(Math.round(Math.min(vc.x1 - vc.x0, vc.y1 - vc.y0) * .3), 8, 2000);
  for (let y = 0; y < sz; y++) for (let x = 0; x < sz; x++) setCell(cx - (sz>>1) + x, cy - (sz>>1) + y, Math.random() < p ? 1 : 0);
  needRender = true;
}
$('#btnNoise').onclick = () => noise(false);
$('#btnNoiseC').onclick = () => noise(true);

/* --- rule --- */
$('#inRule').addEventListener('change', e => { pushUndo(); setRule(e.target.value); });
$('#inRule').addEventListener('keydown', e => { if (e.key === 'Enter') e.target.blur(); });
(() => {
  const el = $('#ruleChips');
  RULE_CHIPS.forEach(r => { const b = document.createElement('button'); b.className = 'chip mono'; b.dataset.r = r; b.textContent = r; b.onclick = () => { if (r === rule) return; pushUndo(); setRule(r); }; el.appendChild(b); });
})();

/* ====================== presets ====================== */
function mulberry(a){ return () => { a |= 0; a = a + 0x6D2B79F5 | 0; let t = Math.imul(a ^ a >>> 15, 1 | a); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296; }; }
// coordinates are relative to the origin (0,0); R = extent for "long" features
const PRESETS = [
  { name:'クラシック', desc:'1匹 → 約1万歩でハイウェイ', build:p => p.ant(0, 0, 0) },
  { name:'ふたご', desc:'背中合わせの2匹', build:p => { p.ant(0, -1, 0); p.ant(0, 1, 2); } },
  { name:'四方の守護者', desc:'外を向いた4匹・左右対称', build:p => { p.ant(0, -1, 0); p.ant(1, 0, 1); p.ant(0, 1, 2); p.ant(-1, 0, 3); } },
  { name:'黒い正方形', desc:'黒いブロックの中から脱出', build:p => { p.rect(-12, -12, 24, 24, 1); p.ant(0, 0, 0); } },
  { name:'市松模様', desc:'チェッカーの上を歩く', build:p => { for (let y = -18; y < 18; y++) for (let x = -18; x < 18; x++) if ((x+y) & 1) p.set(x, y, 1); p.ant(0, 0, 0); } },
  { name:'リングの檻', desc:'円の中に閉じ込めると…', build:p => { const r = 20; for (let t = 0; t < 1000; t++){ const a = t/1000*Math.PI*2; p.set(Math.round(r*Math.cos(a)), Math.round(r*Math.sin(a)), 1); } p.ant(0, 0, 0); } },
  { name:'十字路', desc:'黒い線と交差する2匹', build:p => { for (let i = -p.R; i <= p.R; i++){ p.set(i, 0, 1); p.set(0, i, 1); } p.ant(-12, -12, 0); p.ant(12, 12, 2); } },
  { name:'アリの行列', desc:'横一列に並んだ9匹', build:p => { for (let i = 0; i < 9; i++) p.ant(-32 + i*8, 0, 0); } },
  { name:'ランダムの海', desc:'ノイズの中のアリ', build:p => { const r = mulberry(7); for (let y = -25; y < 25; y++) for (let x = -25; x < 25; x++) if (r() < .5) p.set(x, y, 1); p.ant(0, 0, 0); } },
  { name:'すれ違い', desc:'離れた2匹がぶつかる', build:p => { p.ant(-22, 0, 1); p.ant(22, 3, 3); } },
  { name:'ストライプ', desc:'縦縞の上で迷走', build:p => { for (let x = -30; x < 30; x += 2) for (let y = -30; y < 30; y++) p.set(x, y, 1); p.ant(0, 0, 0); } },
  { name:'カオス', desc:'RLR：永遠に混沌', rule:'RLR', build:p => p.ant(0, 0, 0) },
  { name:'対称な脳', desc:'LLRR：左右対称に成長', rule:'LLRR', build:p => p.ant(0, 0, 0) },
  { name:'四角を描く', desc:'LRRRRRLLR：四角く塗る', rule:'LRRRRRLLR', build:p => p.ant(0, 0, 0) },
  { name:'三角形', desc:'RRLLLRLLLRRR：三角に成長', rule:'RRLLLRLLLRRR', build:p => p.ant(0, 0, 0) },
  { name:'うねるハイウェイ', desc:'LLRRRLRLRLLR', rule:'LLRRRLRLRLLR', build:p => p.ant(0, 0, 0) },
];
function applyPreset(pr){
  pushUndo();
  clearChunks(); ants = []; antColorIdx = 0;
  setRule(pr.rule || 'RL', true);
  pr.build({
    R: 400,
    set(x, y, v = 1){ setCell(Math.round(x), Math.round(y), v); },
    rect(x, y, w, h, v = 1){ for (let j = 0; j < h; j++) for (let i = 0; i < w; i++) setCell(Math.round(x)+i, Math.round(y)+j, v); },
    ant(x, y, d = 0){ ants.push({ x:Math.round(x), y:Math.round(y), d:d & 3, c:(antColorIdx++) % ANT_COLORS.length, ch:null }); }
  });
  newBoardState(); fitBox(-60, -60, 60, 60);
  toast(`「${pr.name}」を読み込みました`);
}
function drawThumbFromGrid(canvas, g, w, h, a){
  let x0 = w, y0 = h, x1 = -1, y1 = -1;
  for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) if (g[y*w+x]){ if (x < x0) x0 = x; if (x > x1) x1 = x; if (y < y0) y0 = y; if (y > y1) y1 = y; }
  for (const t of a){ x0 = Math.min(x0, t.x); x1 = Math.max(x1, t.x); y0 = Math.min(y0, t.y); y1 = Math.max(y1, t.y); }
  if (x1 < 0){ x0 = y0 = 0; x1 = w-1; y1 = h-1; }
  const cx = (x0 + x1) / 2, cy = (y0 + y1) / 2;
  const side = Math.min(w, Math.max(40, Math.max(x1 - x0, y1 - y0) + 10));
  x0 = Math.round(cx - side/2); y0 = Math.round(cy - side/2);
  canvas.width = canvas.height = side;
  const c = canvas.getContext('2d'), id = c.createImageData(side, side), b = new Uint32Array(id.data.buffer);
  for (let y = 0; y < side; y++) for (let x = 0; x < side; x++){
    const gx = x + x0, gy = y + y0;
    b[y*side+x] = PAL32[(gx >= 0 && gy >= 0 && gx < w && gy < h) ? g[gy*w+gx] % 12 : 0];
  }
  c.putImageData(id, 0, 0);
  const r = Math.max(1, Math.round(side / 60));
  for (const t of a){ c.fillStyle = ANT_COLORS[t.c % ANT_COLORS.length]; c.fillRect(t.x - x0 - r, t.y - y0 - r, r*2+1, r*2+1); }
}
function simulateThumb(pr){
  const S = 180, O = S >> 1, g = new Uint8Array(S*S), A = []; let ci = 0;
  const put = (x, y, v) => { x = Math.round(x) + O; y = Math.round(y) + O; if (x >= 0 && y >= 0 && x < S && y < S) g[y*S+x] = v; };
  pr.build({ R: O, set:(x, y, v = 1) => put(x, y, v),
    rect:(x, y, w, h, v = 1) => { for (let j = 0; j < h; j++) for (let i = 0; i < w; i++) put(x+i, y+j, v); },
    ant:(x, y, d = 0) => A.push({ x:Math.round(x)+O, y:Math.round(y)+O, d:d & 3, c:(ci++) % ANT_COLORS.length }) });
  const r = pr.rule || 'RL', t = [...r].map(ch => TURN[ch]), n = r.length;
  for (let s = 0; s < 12000; s++){
    for (const q of A){
      const i = q.y*S + q.x, v = g[i];
      q.d = (q.d + t[v]) & 3; g[i] = v+1 === n ? 0 : v+1;
      q.x = (q.x + DX[q.d] + S) % S; q.y = (q.y + DY[q.d] + S) % S;
    }
  }
  return { g, A, S };
}
function renderPresets(){
  const el = $('#presetGrid'); el.innerHTML = '';
  PRESETS.forEach((pr, idx) => {
    const b = document.createElement('button'); b.className = 'card' + (pr.rule ? ' adv' : '');
    const c = document.createElement('canvas'); c.width = c.height = 150;
    b.appendChild(c);
    if (pr.rule){ const t = document.createElement('span'); t.className = 'tag'; t.textContent = pr.rule.length > 7 ? pr.rule.slice(0,6) + '…' : pr.rule; b.appendChild(t); }
    b.insertAdjacentHTML('beforeend', `<div class="meta"><b>${pr.name}</b><small>${pr.desc}</small></div>`);
    b.onclick = () => applyPreset(pr);
    el.appendChild(b);
    setTimeout(() => { const { g, A, S } = simulateThumb(pr); drawThumbFromGrid(c, g, S, S, A); }, 30 + idx*15);
  });
}

/* ====================== saved layouts ====================== */
const SAVE_KEY = 'langton.saves.v1';
function b64enc(bytes){ let s = ''; for (let i = 0; i < bytes.length; i += 8192) s += String.fromCharCode.apply(null, bytes.subarray(i, i+8192)); return btoa(s); }
function b64dec(str){ const s = atob(str), b = new Uint8Array(s.length); for (let i = 0; i < s.length; i++) b[i] = s.charCodeAt(i); return b; }
function encodeGrid(g){
  const out = [];
  for (let i = 0; i < g.length;){
    const v = g[i]; let j = i; while (j < g.length && g[j] === v) j++;
    let run = j - i; out.push(v);
    while (run >= 128){ out.push((run & 127) | 128); run = Math.floor(run / 128); }
    out.push(run); i = j;
  }
  return b64enc(Uint8Array.from(out));
}
function decodeGrid(str, len){
  const b = b64dec(str), g = new Uint8Array(len); let p = 0, i = 0;
  while (i < b.length && p < len){
    const v = b[i++]; let run = 0, mul = 1, byte;
    do { byte = b[i++]; run += (byte & 127) * mul; mul *= 128; } while (byte & 128);
    g.fill(v, p, Math.min(len, p + run)); p += run;
  }
  return g;
}
// thumbnail from a snapshot {cs, ants}
function makeThumb(s){
  const T = 160, c = document.createElement('canvas'); c.width = c.height = T;
  const x = c.getContext('2d'); x.fillStyle = PAL[0]; x.fillRect(0, 0, T, T);
  const map = new Map(); let bx0 = Infinity, by0 = Infinity, bx1 = -Infinity, by1 = -Infinity;
  for (const [cx, cy, d] of s.cs){
    let any = false; for (let i = 0; i < CN; i++) if (d[i]){ any = true; break; }
    if (!any) continue;
    map.set(ckey(cx, cy), d);
    bx0 = Math.min(bx0, cx*CS); by0 = Math.min(by0, cy*CS); bx1 = Math.max(bx1, cx*CS + CS - 1); by1 = Math.max(by1, cy*CS + CS - 1);
  }
  for (const a of s.ants){ bx0 = Math.min(bx0, a.x - 8); by0 = Math.min(by0, a.y - 8); bx1 = Math.max(bx1, a.x + 8); by1 = Math.max(by1, a.y + 8); }
  if (bx0 === Infinity) return c.toDataURL('image/png');
  const side = Math.max(bx1 - bx0 + 1, by1 - by0 + 1, 32);
  const ox = (bx0 + bx1) / 2 - side/2, oy = (by0 + by1) / 2 - side/2, k = side / T;
  const id = x.createImageData(T, T), b = new Uint32Array(id.data.buffer);
  for (let py = 0; py < T; py++) for (let px = 0; px < T; px++){
    const gx = Math.floor(ox + (px + .5)*k), gy = Math.floor(oy + (py + .5)*k);
    const d = map.get(ckey(gx >> CSH, gy >> CSH));
    b[py*T+px] = PAL32[d ? d[((gy & CM) << CSH) | (gx & CM)] % 12 : 0];
  }
  x.putImageData(id, 0, 0);
  for (const a of s.ants.slice(0, 2000)){ x.fillStyle = ANT_COLORS[a.c % ANT_COLORS.length]; x.beginPath(); x.arc((a.x + .5 - ox)/k, (a.y + .5 - oy)/k, Math.max(2, 1/k*.7), 0, Math.PI*2); x.fill(); }
  return c.toDataURL('image/png');
}
let saves = store.get(SAVE_KEY, []);
function persistSaves(){ if (!store.set(SAVE_KEY, saves)){ toast('保存容量がいっぱいです。古い配置を削除してください'); return false; } return true; }
function saveCurrent(){
  const useInit = saveWhat === 'init' && initial && steps > 0;
  if (saveWhat === 'init' && !useInit) toast('まだ再生していないので今の盤面を保存します');
  const src = useInit ? initial : snapshot();
  const name = $('#inSaveName').value.trim() || `マイ配置 ${saves.length + 1}`;
  const cs = [];
  for (const [cx, cy, d] of src.cs){ let any = false; for (let i = 0; i < CN; i++) if (d[i]){ any = true; break; } if (any) cs.push([cx, cy, encodeGrid(d)]); }
  const item = { v: 2, id: Date.now().toString(36) + Math.random().toString(36).slice(2,6), name, rule: src.rule,
    chunks: cs, ants: src.ants.map(a => [a.x, a.y, a.d, a.c]), thumb: makeThumb(src), date: Date.now() };
  saves.unshift(item);
  if (!persistSaves()){ saves.shift(); return; }
  $('#inSaveName').value = '';
  renderSaves(); toast(`「${name}」を保存しました`);
}
function loadSave(item){
  pushUndo();
  clearChunks();
  if (item.chunks){
    for (const [cx, cy, str] of item.chunks){ const c = newChunk(cx, cy); c.d.set(decodeGrid(str, CN)); rebuildChunk(c); }
  } else if (item.grid){ // v1 (fixed-size board) → center at origin
    const g = decodeGrid(item.grid, item.W * item.H), ox = -(item.W >> 1), oy = -(item.H >> 1);
    for (let y = 0; y < item.H; y++) for (let x = 0; x < item.W; x++){ const v = g[y*item.W+x]; if (v) setCell(x + ox, y + oy, v); }
    item._ox = ox; item._oy = oy;
  }
  const ox = item._ox || 0, oy = item._oy || 0;
  ants = (item.ants || []).map(([x, y, d, c]) => ({ x: x + ox, y: y + oy, d, c: c || 0, ch: null })); antColorIdx = ants.length;
  setRule(item.rule || 'RL', true);
  newBoardState(); fit(); toast(`「${item.name}」を読み込みました`);
}
function renderSaves(){
  const el = $('#savedGrid'); el.innerHTML = '';
  if (!saves.length){ el.innerHTML = '<div class="empty" style="grid-column:1/-1">まだ保存した配置はありません。<br>盤面を描いて「保存」を押してみましょう。</div>'; return; }
  saves.forEach(item => {
    const b = document.createElement('div'); b.className = 'card'; b.style.cursor = 'pointer';
    b.innerHTML = `<img alt="" src="${item.thumb}"><span class="tag"></span>
      <button class="del" title="削除"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="3" stroke-linecap="round"><path d="M6 6l12 12M18 6 6 18"/></svg></button>
      <div class="meta"><b></b><small>アリ${(item.ants || []).length}匹 · ${new Date(item.date || Date.now()).toLocaleDateString('ja-JP')}</small></div>`;
    b.querySelector('.tag').textContent = item.rule || 'RL';
    b.querySelector('.meta b').textContent = item.name;
    b.onclick = () => loadSave(item);
    b.querySelector('.del').onclick = ev => {
      ev.stopPropagation();
      if (!confirm(`「${item.name}」を削除しますか？`)) return;
      saves = saves.filter(s => s.id !== item.id); persistSaves(); renderSaves();
    };
    el.appendChild(b);
  });
}
$('#btnSave').onclick = saveCurrent;
$('#inSaveName').addEventListener('keydown', e => { if (e.key === 'Enter') saveCurrent(); });
function setSaveWhat(v){ saveWhat = v; $$('#saveWhatSeg button').forEach(b => b.classList.toggle('on', b.dataset.v === v)); }
$$('#saveWhatSeg button').forEach(b => b.onclick = () => setSaveWhat(b.dataset.v));
$('#btnExport').onclick = () => {
  if (!saves.length){ toast('書き出す配置がありません'); return; }
  const blob = new Blob([JSON.stringify({ app:'langtons-ant', version:2, saves })], { type:'application/json' });
  const a = document.createElement('a'); a.href = URL.createObjectURL(blob); a.download = 'langtons-ant-layouts.json'; a.click();
  setTimeout(() => URL.revokeObjectURL(a.href), 2000);
};
$('#btnImport').onclick = () => $('#fileImport').click();
$('#fileImport').onchange = async e => {
  const f = e.target.files[0]; if (!f) return;
  try{
    const data = JSON.parse(await f.text());
    const list = (data.saves || []).filter(s => s && (s.chunks || s.grid));
    const ids = new Set(saves.map(s => s.id));
    let n = 0; for (const s of list){ if (!ids.has(s.id)){ saves.push(s); n++; } }
    persistSaves(); renderSaves(); toast(`${n}件読み込みました`);
  }catch(err){ toast('ファイルを読み込めませんでした'); }
  e.target.value = '';
};

/* ====================== share link ====================== */
const b64url = b => b64enc(b).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '');
const unb64url = t => { t = t.replace(/-/g, '+').replace(/_/g, '/'); return b64dec(t + '='.repeat((4 - t.length % 4) % 4)); };
async function deflate(str){
  const st = new Blob([str]).stream().pipeThrough(new CompressionStream('deflate-raw'));
  return new Uint8Array(await new Response(st).arrayBuffer());
}
async function inflate(bytes){
  const st = new Blob([bytes]).stream().pipeThrough(new DecompressionStream('deflate-raw'));
  return await new Response(st).text();
}
async function shareLink(){
  try{
    const src = (initial && steps > 0) ? initial : snapshot();
    const cs = [];
    for (const [cx, cy, d] of src.cs){ let any = false; for (let i = 0; i < CN; i++) if (d[i]){ any = true; break; } if (any) cs.push([cx, cy, encodeGrid(d)]); }
    const data = JSON.stringify({ r: src.rule, c: cs, a: src.ants.map(a => [a.x, a.y, a.d, a.c]) });
    const code = b64url(await deflate(data));
    if (code.length > 60000){ toast('配置が大きすぎてリンクにできません（JSON書き出しを使ってください）'); return; }
    const url = location.origin + location.pathname + '#s=' + code;
    try{ await navigator.clipboard.writeText(url); toast(steps > 0 ? '再生前の初期配置をリンクにしてコピーしました' : '共有リンクをコピーしました'); }
    catch(e){ window.prompt('このリンクをコピーしてください', url); }
  }catch(e){ toast('このブラウザでは共有リンクを作れません'); }
}
async function loadFromHash(){
  const m = location.hash.match(/^#s=([A-Za-z0-9_-]+)/);
  if (!m) return false;
  try{
    const o = JSON.parse(await inflate(unb64url(m[1])));
    loadSave({ name: '共有された配置', chunks: o.c || [], ants: o.a || [], rule: o.r || 'RL' });
    undoStack.length = 0;
  }catch(e){ toast('共有リンクを読み込めませんでした'); }
  history.replaceState(null, '', location.pathname + location.search);
  return true;
}
$('#btnShare').onclick = shareLink;
addEventListener('hashchange', loadFromHash);

/* ====================== misc ====================== */
let toastTimer;
function toast(msg){ const t = $('#toast'); t.textContent = msg; t.classList.add('show'); clearTimeout(toastTimer); toastTimer = setTimeout(() => t.classList.remove('show'), 2000); }
function updateStats(){ $('#stSteps').textContent = fmt(steps); $('#stAnts').textContent = fmt(ants.length); }
let spsT = performance.now(), spsSmooth = 0;
setInterval(() => {
  const now = performance.now(), sps = statSteps * 1000 / (now - spsT); statSteps = 0; spsT = now;
  spsSmooth = running ? (spsSmooth*.5 + sps*.5) : 0;
  $('#stSps').textContent = (spsSmooth >= 1e6 ? (spsSmooth/1e6).toFixed(1) + 'M' : spsSmooth >= 1e4 ? (spsSmooth/1e3).toFixed(0) + 'k' : fmt(spsSmooth)) + '/s';
  updateStats();
}, 250);

document.addEventListener('keydown', e => {
  if (e.target.matches('input, textarea, select')) return;
  const k = e.key;
  if (k === 'Escape'){ if (pendingJump){ cancelJump(); toast('中断しました'); } else if (running) pause(); return; }
  if (k === ' ' && e.shiftKey && advanced){ e.preventDefault(); if (!e.repeat) toggleReverse(); return; }
  if (k === ' '){ e.preventDefault(); if (!e.repeat){ spaceDown = true; spaceUsedForPan = false; } return; }
  if ((e.ctrlKey || e.metaKey) && k.toLowerCase() === 'z'){ e.preventDefault(); undo(); return; }
  if (e.ctrlKey || e.metaKey || e.altKey) return;
  if (k === 'ArrowRight' || k === '.'){ e.preventDefault(); jumpBy(effJump()); }
  else if (k === 'ArrowLeft' || k === ','){ e.preventDefault(); jumpBy(-effJump()); }
  else if (k === 'Backspace'){ e.preventDefault(); resetToInitial(); }
  else if (k === 'h' || k === 'H') setTool('hand');
  else if (k === 'b' || k === 'B') setTool('brush');
  else if ((k === 'r' || k === 'R') && advanced) setTool('rect');
  else if (k === 'a' || k === 'A') setTool('ant');
  else if (k === 'f' || k === 'F') fit();
  else if (k === 'c' || k === 'C') setFollow(!follow);
  else if (k === 'p' || k === 'P') togglePanel();
  else if (k === '+' || k === '=') zoomAt(innerWidth/2, innerHeight/2, 1.5);
  else if (k === '-') zoomAt(innerWidth/2, innerHeight/2, 1/1.5);
  else if (/^[0-9]$/.test(k)){ const i = k === '0' ? 9 : +k - 1; if (i < nStates){ paintColor = i; renderSwatches(); } }
});
document.addEventListener('keyup', e => {
  if (e.key === ' ' && !e.target.matches('input, textarea, select')){
    e.preventDefault();
    if (!spaceDown) return;
    spaceDown = false;
    if (!spaceUsedForPan) togglePlay();
  }
});

/* ====================== loop ====================== */
let last = performance.now(), acc = 0;
function frame(now){
  const dt = Math.min(now - last, 250); last = now;
  if (pendingJump) runJump(performance.now() + 30);
  else if (running){
    const deadline = performance.now() + 12;
    const run = playDir > 0 ? stepMany : unstepMany;
    if (intervalMs <= 0) run(Infinity, deadline);
    else {
      acc += dt;
      const ticks = Math.floor(acc / intervalMs);
      if (ticks > 0){
        acc -= ticks * intervalMs;
        const want = ticks * perTick;
        const done = run(want, deadline);
        if (done < want) acc = 0;
      }
    }
    if (playDir < 0 && !canRewind()){ pause(); toast(rewindFloor > 0 ? '編集した時点まで戻りました' : 'ステップ0まで戻りました'); }
  }
  followStep();
  if (needRender){ render(); needRender = false; }
  requestAnimationFrame(frame);
}

/* ====================== init ====================== */
function init(){
  if (innerWidth <= 860) document.body.classList.add('panel-hidden');
  const sp = store.get('langton.speed', null);
  setIntervalMs(sp ? sp.ms : 10); setPerTick(sp ? sp.per : 1);
  setAdvanced(store.get('langton.advanced', false), true);
  setBrush(1); setAntDir(0); setSaveWhat('now'); setJumpN(store.get('langton.jump', 1));
  setRangeFill($('#rgNoise'));
  setRule('RL', true);
  ants = [makeAnt(0, 0, 0)];
  setTool('brush'); updatePlayBtn(); updateStats();
  resizeCanvas(); fitBox(-40, -40, 40, 40);
  renderPresets(); renderSaves();
  loadFromHash();
  requestAnimationFrame(frame);
}
addEventListener('resize', resizeCanvas);
init();
