-- Prove2me | solution 1 for RamanujanNotebooks.entry_34_11_7
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T06:20:52.314611+00:00
-- url     : https://prove2.me/submissions/24f72a97-cd52-4467-bedc-c4468013a744

import Mathlib
import Definitions.hex_53.hex_eb.Def_RamanujanNotebooks_ch34_ch34InvariantJ
import Definitions.hex_a4.hex_41.Def_RamanujanNotebooks_ch34_ch34SingularAlpha
import Definitions.hex_41.hex_ea.Def_RamanujanNotebooks_shared_thetaPhi

open RamanujanNotebooks

noncomputable section
open Filter hiding pi
open Topology Complex
open Real (pi)

/- Polynomial certificates. Substitute X = b, Y = b^85. The degree in X is at
most 84 and the sum of absolute coefficients is less than b, so no nonzero
coefficient can disappear through a carry. The expanded list below is used
only in the soundness proof; the kernel computes with integers. -/
private def radix : ℤ := 2 ^ 400
private abbrev Term41 := ℤ × ℕ × ℕ
private def idx (t : Term41) := t.2.1 + 85 * t.2.2
private def mag (t : Term41) := t.1.natAbs
private def mon (x y : ℂ) (t : Term41) := (t.1 : ℂ) * x ^ t.2.1 * y ^ t.2.2
private def pack (t : Term41) := t.1 * radix ^ idx t

private lemma unpack (l : List Term41) (hd : ∀ t ∈ l, t.2.1 ≤ 84)
    (hm : (l.map mag).sum < radix.natAbs) (he : (l.map pack).sum = 0) (x y : ℂ) :
    (l.map (mon x y)).sum = 0 := by
  let c (k : ℕ) (t : Term41) : ℤ := if idx t = k then t.1 else 0
  let r (k : ℕ) (t : Term41) : ℤ := if k ≤ idx t then t.1 * radix ^ (idx t - k) else 0
  have hc (k : ℕ) : ((l.map (c k)).sum).natAbs < radix.natAbs := by
    refine lt_of_le_of_lt ?_ hm
    clear hd hm he
    induction l with
    | nil => simp
    | cons t l ih =>
      simp only [List.map_cons, List.sum_cons]
      refine (Int.natAbs_add_le ..).trans (Nat.add_le_add ?_ ih)
      simp only [c, mag]; split <;> simp
  have step (k : ℕ) (h : (l.map (r k)).sum = 0) :
      (l.map (c k)).sum = 0 ∧ (l.map (r (k+1))).sum = 0 := by
    have eq : r k = fun t => c k t + radix * r (k+1) t := by
      funext t
      unfold r c
      rcases lt_trichotomy (idx t) k with h'|h'|h'
      · simp [h'.ne, not_le.mpr h', show ¬ k+1 ≤ idx t by omega]
      · simp [h']
      · simp only [if_pos h'.le, if_neg h'.ne', if_pos (show k+1 ≤ idx t by omega)]
        rw [show idx t - k = idx t - (k+1) + 1 by omega, pow_succ]; ring
    rw [eq, List.sum_map_add, List.sum_map_mul_left] at h
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      (show radix ∣ (l.map (c k)).sum from ⟨-(l.map (r (k+1))).sum, by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left h⟩) (hc k)
    rw [hz, zero_add] at h
    exact ⟨hz, (mul_eq_zero.mp h).resolve_left (by norm_num [radix])⟩
  have hr (k : ℕ) : (l.map (r k)).sum = 0 := by
    induction k with
    | zero => simp [r]; exact he
    | succ k ih => exact (step k ih).2
  let f (k : ℕ) (t : Term41) := if k ≤ idx t then mon x y t else 0
  have hf (k : ℕ) : (l.map (mon x y)).sum = (l.map (f k)).sum := by
    induction k with
    | zero => simp [f]
    | succ k ih =>
      let z := x ^ (k % 85) * y ^ (k / 85)
      have eq : l.map (f k) = l.map (fun t => (c k t : ℂ) * z + f (k+1) t) := by
        apply List.map_congr_left
        intro t ht
        specialize hd t ht
        unfold f c
        rcases lt_trichotomy (idx t) k with h|h|h
        · simp [h.ne, not_le.mpr h, show ¬ k+1 ≤ idx t by omega]
        · subst k
          simp [mon, z, idx, show (t.2.1 + 85*t.2.2) % 85 = t.2.1 by omega,
            show (t.2.1 + 85*t.2.2) / 85 = t.2.2 by omega, mul_assoc]
        · simp [h.ne', h.le, show k+1 ≤ idx t by omega]
      rw [ih, eq, List.sum_map_add, List.sum_map_mul_right]
      change (l.map ((Int.cast : ℤ → ℂ) ∘ c k)).sum * z + _ = _
      rw [← List.map_map, ← Int.cast_list_sum, (step k (hr k)).1, Int.cast_zero, zero_mul, zero_add]
  obtain ⟨k,hk⟩ : ∃ k, ∀ t ∈ l, idx t < k := by
    clear hd he hm hr hc step hf
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons t l ih =>
      obtain ⟨k,hk⟩ := ih
      refine ⟨k + idx t + 1, fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl|hu
      · omega
      · specialize hk u hu; omega
  rw [hf k, List.map_congr_left (g := fun _ => (0 : ℂ)) (fun t ht => if_neg (not_le.mpr (hk t ht)) : ∀ t ∈ l, f k t = 0)]
  simp

private inductive Ex41 where
  | x | y | num (a : ℤ) | plus (a b : Ex41) | times (a b : Ex41) | power (a : Ex41) (k : ℕ)

private instance : IntCast Ex41 := ⟨.num⟩
private instance : Add Ex41 := ⟨.plus⟩
private instance : Mul Ex41 := ⟨.times⟩
private instance : Pow Ex41 ℕ := ⟨.power⟩

private def value (x y : ℂ) : Ex41 → ℂ
  | .x => x
  | .y => y
  | .num a => a
  | .plus a b => value x y a + value x y b
  | .times a b => value x y a * value x y b
  | .power a k => value x y a ^ k

private structure Code41 where
  n : ℤ
  s : ℕ
  d : ℕ

private def prod41 (a b : Code41) : Code41 := ⟨a.n * b.n, a.s * b.s, a.d + b.d⟩
private def code : Ex41 → Code41
  | .x => ⟨radix,1,1⟩
  | .y => ⟨radix^85,1,0⟩
  | .num a => ⟨a,a.natAbs,0⟩
  | .plus a b => ⟨(code a).n + (code b).n, (code a).s + (code b).s, max (code a).d (code b).d⟩
  | .times a b => prod41 (code a) (code b)
  | .power a k => ⟨(code a).n ^ k, (code a).s ^ k, (code a).d * k⟩

private def Good41 (x y : ℂ) (a : Code41) (z : ℂ) : Prop :=
  ∃ l : List Term41, (l.map pack).sum = a.n ∧ (l.map mag).sum = a.s ∧
    (∀ t ∈ l, t.2.1 ≤ a.d) ∧ (l.map (mon x y)).sum = z
private def times41 (t u : Term41) : Term41 := (t.1*u.1,t.2.1+u.2.1,t.2.2+u.2.2)

private lemma dist41 {R : Type} [Semiring R] (g : Term41 → R)
    (hg : ∀ t u, g (times41 t u) = g t * g u) (l m : List Term41) :
    ((l.flatMap fun t => m.map (times41 t)).map g).sum = (l.map g).sum * (m.map g).sum := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons, add_mul]
    simp only [List.map_map, Function.comp_def, hg, List.sum_map_mul_left]

private lemma good_mul {x y z w : ℂ} {a b : Code41} (ha : Good41 x y a z) (hb : Good41 x y b w) :
    Good41 x y (prod41 a b) (z*w) := by
  obtain ⟨l,hl,sl,dl,vl⟩ := ha
  obtain ⟨m,hm,sm,dm,vm⟩ := hb
  refine ⟨l.flatMap (fun t => m.map (times41 t)), ?_, ?_, ?_, ?_⟩
  · rw [dist41 pack, hl, hm]; rfl
    intro t u; simp only [pack, idx, times41]
    rw [show t.2.1 + u.2.1 + 85 * (t.2.2 + u.2.2) = t.2.1 + 85*t.2.2 + (u.2.1+85*u.2.2) by omega, pow_add]; ring
  · rw [dist41 mag (by intros; exact Int.natAbs_mul ..), sl, sm]; rfl
  · intro v hv
    obtain ⟨t,ht,hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    exact Nat.add_le_add (dl t ht) (dm u hu)
  · rw [dist41 (mon x y), vl, vm]
    intro t u; simp only [mon, times41, Int.cast_mul, pow_add]; ring

private lemma good_code (x y : ℂ) (e : Ex41) : Good41 x y (code e) (value x y e) := by
  induction e with
  | x => exact ⟨[(1,1,0)], by simp [code, pack, idx, mag, value, mon]⟩
  | y => exact ⟨[(1,0,1)], by simp [code, pack, idx, mag, value, mon]⟩
  | num a => exact ⟨[(a,0,0)], by simp [code, pack, idx, mag, value, mon]⟩
  | plus a b ha hb =>
    obtain ⟨l,hl,sl,dl,vl⟩ := ha
    obtain ⟨m,hm,sm,dm,vm⟩ := hb
    refine ⟨l++m, ?_⟩
    simp only [List.map_append, List.sum_append, hl, sl, vl, hm, sm, vm, code, value, true_and, and_true]
    intro t ht
    exact (List.mem_append.mp ht).elim (fun h => le_max_of_le_left (dl t h)) (fun h => le_max_of_le_right (dm t h))
  | times a b ha hb => exact good_mul ha hb
  | power a k ha =>
    simp only [code, value]
    induction k with
    | zero => exact ⟨[(1,0,0)], by simp [pack, idx, mag, mon]⟩
    | succ k ih =>
      rw [pow_succ, pow_succ, pow_succ, Nat.mul_succ]
      exact good_mul ih ha

private lemma check41 (e : Ex41) (h : (code e).d ≤ 84 ∧ (code e).s < radix.natAbs ∧ (code e).n = 0)
    (x y : ℂ) : value x y e = 0 := by
  obtain ⟨l, hl, sl, dl, vl⟩ := good_code x y e
  exact vl.symm.trans (unpack l (fun t ht => (dl t ht).trans h.1) (sl.trans_lt h.2.1) (hl.trans h.2.2) x y)

/- Coefficients of the degree 41 equation for θ₂/θ₃. Separate the four
residue classes of the first exponent mod 4. Symmetry under interchange
and simultaneous reciprocation leaves only the following triangles. -/
private def odd1 : List (List ℤ) := [
  [-1099511627776,5634997092352,-12150462480384,14285598097408,-9914898448384,
   4103979663360,-972553650176,118712950784,-5929631232,68048192,-14186],
  [-877390530705620992,-296255943987953664,4458324325686050816,4875424192272531456,
   -28343849733529796608,34901946740936384512,-18679774305610536960,3989083324178072384,-27513704305122156],
  [7636549314222751744,462887259933027336192,-1738686786819396272128,1858177577809243267072,
   -203609409363642259456,-591707700682445803264,201609694584747080926],
  [-3835744187122137956352,12095371930341808971776,-19645831668743596042240,
   14002379235137089635584,-2473133433313651435024],
  [-39458187584239188104192,56642414021636922339712,-41379458766994013055860],
  [-77652832170684296737032]]

private def odd3 : List (List ℤ) := [
  [1949708993953792,-97369580069978112,407870554578616320,-937939243756421120,
   1399877062770032640,-1239777994519609344,564577295495528448,-100870065920984064,
   1682409798364032,-147369514072],
  [12429147689004826624,-109317166566542934016,307210845999316598784,-546879776633166757888,
   680605500709824102400,-468978912135307373568,116445508779301934080,8580539327814239336],
  [60442718800720166912,2218545433765693358080,-6221288418948276748288,4860393253665645960192,
   270158921904744538624,-1195687251894224469216],
  [-16377466278167945674752,32630157771275250881536,-31170440506395328640000,12591186085603164776352],
  [-69467799013761383619328,69235091090572409087280]]

private def even2 : List (List ℤ) := [
  [-439529773203456,3560437694070784,-8442370253127680,6283538345230336,2628691578322944,
   -5320152869437440,1547081486794752,181215569071616,1088151545600,70733405],
  [379470037162917888,7014571696275324928,-43298805899881086976,83804262907387052032,
   -96515247407023521792,105346733021840211968,-83973984534146714112,26513304907197624320,729694183041891930],
  [-3409868546686058496,-91552545014949085184,310583384760226152448,683059071169779859456,
   -3939968645660279930880,5264041790723226736128,-2483997939339788080128,234731265787175153693],
  [7740012665581338624,562232436194753380352,-1079584027217795743744,-3567081944355986341888,
   12109599422648952978944,-17212777833945686179840,11747842310855488796120],
  [-5045737019016216576,-1626850490383281356800,4293186534027032166400,-2648876544949748741632,
   -14201466515801395580416,26032447384833595519258],
  [-2952174728256159744,2155469193959652392960,-10988092644589821984256,16548984064840118054912,-1585060081439732965252],
  [5124409155454599168,-1197550123988556525056,11583333667128820562944,-21490803145279104028670],
  [-2103059854643000832,120030690075582472192,-4194047296048208293608],
  [267268893988273920,70935438128959082089],
  [118926187621434]]

private def sym41 (l : List (List ℤ)) (n i j : ℕ) : ℤ :=
  (l[min (min i j) (n - max i j)]?.getD [])[max i j - min i j]?.getD 0
private def asym41 (i j : ℕ) : ℤ :=
  if i = 10 then 0 else (even2[min i (9-j)]?.getD [])[min j (9-i)]?.getD 0

private def sums41 (f : ℕ → Ex41) : ℕ → Ex41
  | 0 => .num 0
  | n+1 => sums41 f n + f n
private def blk (m n : ℕ) (f : ℕ → ℕ → ℤ) (a b c d : Ex41) :=
  sums41 (fun i => sums41 (fun j =>
    Ex41.num (f i j) * a^i * b^(m-i) * c^j * d^(n-j)) (n+1)) (m+1)
private def form (m n : ℕ) (f : ℕ → ℕ → ℤ) (a b c d : ℂ) :=
  ∑ i ∈ Finset.range (m+1), ∑ j ∈ Finset.range (n+1),
    (f i j : ℂ) * a^i * b^(m-i) * c^j * d^(n-j)

private lemma vadd (x y : ℂ) (a b : Ex41) : value x y (a+b) = value x y a + value x y b := rfl
private lemma vmul (x y : ℂ) (a b : Ex41) : value x y (a*b) = value x y a * value x y b := rfl
private lemma vpow (x y : ℂ) (a : Ex41) (n : ℕ) : value x y (a^n) = value x y a ^ n := rfl
private lemma vsum (x y : ℂ) (f : ℕ → Ex41) (n : ℕ) :
    value x y (sums41 f n) = ∑ i ∈ Finset.range n, value x y (f i) := by
  induction n with
  | zero => simp [sums41, value]
  | succ n ih => rw [sums41, vadd, ih, Finset.sum_range_succ]
private lemma vblk (x y : ℂ) (m n : ℕ) (f : ℕ → ℕ → ℤ) (a b c d : Ex41) :
    value x y (blk m n f a b c d) = form m n f (value x y a) (value x y b) (value x y c) (value x y d) := by
  simp only [blk, vsum, vpow, value, form]

section
variable {R : Type} [Mul R] [Add R] [Pow R ℕ]
private def U41 (B : R → R → R → R → R) (a b c d : R) := a^10*d^10 + c*B a b c d
private def E41 (U : R → R → R → R → R) (a b c d : R) :=
  a*d*U (a^2) (b^2) (c^2) (d^2) + b*c*U (c^2) (d^2) (a^2) (b^2)
private def O41 (W Z : R → R → R → R → R) (a b c d : R) :=
  W (a^2) (b^2) (c^2) (d^2) + a*b*c*d*Z (a^2) (b^2) (c^2) (d^2)
private def P41 (E O : R → R → R → R → R) (a b c d : R) :=
  E (a^2) (b^2) (c^2) (d^2) + a*b*c*d*O (a^2) (b^2) (c^2) (d^2)
end

private abbrev B41 := form 10 9 asym41
private abbrev W41 := form 10 10 (sym41 odd1 10)
private abbrev Z41 := form 9 9 (sym41 odd3 9)
private abbrev U := U41 B41
private abbrev Ev := E41 U
private abbrev Od := O41 W41 Z41
private abbrev P := P41 Ev Od
private abbrev ue := U41 (blk 10 9 asym41)
private abbrev ee := E41 ue
private abbrev oe := O41 (blk 10 10 (sym41 odd1 10)) (blk 9 9 (sym41 odd3 9))
private abbrev pe := P41 ee oe

private def dupCert : Ex41 :=
  let u := Ex41.x
  let v := Ex41.y
  let a := Ex41.num 2*u
  let b := Ex41.num 1+u^2
  let c := Ex41.num 2*v
  let d := Ex41.num 1+v^2
  ee a b c d ^ 2 + Ex41.num (-1)*a*b*c*d*oe a b c d ^ 2 +
    Ex41.num (-4398046511104)*pe u (.num 1) v (.num 1)*pe (.num 1) u v (.num 1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma dupChecked : (code dupCert).d ≤ 84 ∧ (code dupCert).s < radix.natAbs ∧ (code dupCert).n = 0 := by
  decide +kernel

/- Eliminate fourth roots on X⁴ = u, Y⁴ = (u-1)/u. The norm of P,
multiplied by u^42, factors in the two homogeneous coordinates for j/256. -/
private def factors {R : Type} [Add R] [Mul R] [Pow R ℕ] (k : ℤ → R) (g h : R) :=
  (g + k 3456000*h) * (g + k 1025536768128000*h) *
  (g^2 + k 1671346137600*g*h + k 1987172352000*h^2) *
  (g^3 + k 10515264000*g^2*h + k (-633088000000)*g*h^2 + k 32768000000000*h^3) *
  (g^3 + k 47590472007936*g^2*h + k (-809353435594752)*g*h^2 + k 4017859042738176*h^3) *
  (g^4 + k 378537277152000*g^3*h + k (-678678453008384000)*g^2*h^2 +
    k 1215711334629376000000*g*h^3 + k 8713887079727104000000*h^4)

private def cmCert : Ex41 :=
  let u := Ex41.x
  let v := u + .num (-1)
  let a := ue u (.num 1) v u
  let b := ue v u u (.num 1)
  let w := blk 10 10 (sym41 odd1 10) u (.num 1) v u
  let z := blk 9 9 (sym41 odd3 9) u (.num 1) v u
  (u^2*a^2 + v*b^2 + Ex41.num (-2)*u^2*v*w*z)^2 +
    Ex41.num (-1)*u^2*v*(w^2 + u^2*v*z^2 + Ex41.num (-2)*a*b)^2 +
    Ex41.num (-1)*factors Ex41.num ((u*v + .num 1)^3) (u^2*v^2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma cmChecked : (code cmCert).d ≤ 84 ∧ (code cmCert).s < radix.natAbs ∧ (code cmCert).n = 0 := by
  decide +kernel

private lemma vu (x y : ℂ) (a b c d : Ex41) :
    value x y (ue a b c d) = U (value x y a) (value x y b) (value x y c) (value x y d) := by
  simp only [ue, U, U41, vadd, vmul, vpow, vblk, B41]
private lemma ve (x y : ℂ) (a b c d : Ex41) :
    value x y (ee a b c d) = Ev (value x y a) (value x y b) (value x y c) (value x y d) := by
  simp only [ee, Ev, E41, vadd, vmul, vpow, vu]
private lemma vo (x y : ℂ) (a b c d : Ex41) :
    value x y (oe a b c d) = Od (value x y a) (value x y b) (value x y c) (value x y d) := by
  simp only [oe, Od, O41, vadd, vmul, vpow, vblk, W41, Z41]
private lemma vp (x y : ℂ) (a b c d : Ex41) :
    value x y (pe a b c d) = P (value x y a) (value x y b) (value x y c) (value x y d) := by
  simp only [pe, P, P41, vadd, vmul, vpow, ve, vo]

private lemma dupPoly (x y : ℂ) :
    let b := 1+x^2
    let d := 1+y^2
    Ev (2*x) b (2*y) d ^ 2 - (2*x)*b*(2*y)*d*Od (2*x) b (2*y) d ^ 2 =
      2^42 * P x 1 y 1 * P 1 x y 1 := by
  have h := check41 _ dupChecked x y
  simp only [dupCert, vadd, vpow, ve, vo, vp, value, Int.cast_neg, Int.cast_one, Int.cast_ofNat] at h
  dsimp only
  linear_combination h

private lemma cmPoly (u : ℂ) :
    let v := u-1
    let a := U u 1 v u
    let b := U v u u 1
    let w := W41 u 1 v u
    let z := Z41 u 1 v u
    factors Int.cast ((u*v+1)^3) (u^2*v^2) =
      (u^2*a^2 + v*b^2 - 2*u^2*v*w*z)^2 - u^2*v*(w^2 + u^2*v*z^2 - 2*a*b)^2 := by
  have h := check41 _ cmChecked u 0
  simp only [cmCert, factors, vadd, vpow, vu, vblk, value, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, ← sub_eq_add_neg] at h
  simp only [factors, Int.cast_neg, Int.cast_ofNat, W41, Z41]
  linear_combination -h

private lemma scaleForm (m n : ℕ) (f : ℕ → ℕ → ℤ) (x y r s : ℂ) :
    form m n f (x*r) r (y*s) s = r^m * s^n * form m n f x 1 y 1 := by
  unfold form
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hr : r^i * r^(m-i) = r^m := by rw [← pow_add, Nat.add_sub_of_le (Finset.mem_range_succ_iff.mp hi)]
  have hs : s^j * s^(n-j) = s^n := by rw [← pow_add, Nat.add_sub_of_le (Finset.mem_range_succ_iff.mp hj)]
  rw [← hr, ← hs, mul_pow, mul_pow]; ring

private lemma scaleU (x y r s : ℂ) : U (x*r) r (y*s) s = r^10*s^10*U x 1 y 1 := by
  unfold U U41 B41
  rw [scaleForm]; ring

private lemma scaleEO (x y r s : ℂ) :
    Ev (x*r) r (y*s) s = r^21*s^21*Ev x 1 y 1 ∧
    Od (x*r) r (y*s) s = r^20*s^20*Od x 1 y 1 := by
  simp only [Ev, E41, Od, O41, W41, Z41, mul_pow, one_pow, scaleForm, scaleU]
  constructor <;> ring

private lemma pDup (X Y x y : ℂ) (hx : X^2*(1+x^2) = 2*x) (hy : Y^2*(1+y^2) = 2*y) :
    ((1+x^2)*(1+y^2))^42 * P X 1 Y 1 * P (-X) 1 Y 1 = 2^42 * P x 1 y 1 * P 1 x y 1 := by
  rw [← dupPoly]
  rw [← hx, ← hy, (scaleEO ..).1, (scaleEO ..).2]
  generalize 1+x^2 = r, 1+y^2 = s
  simp only [P, P41, neg_sq, one_pow]
  ring

private lemma pCM (X Y : ℂ) (hp : P X 1 Y 1 = 0) (hv : Y^4*X^4 = X^4-1) :
    factors Int.cast ((X^4*(X^4-1)+1)^3) ((X^4)^2*(X^4-1)^2) = 0 := by
  rw [cmPoly]
  rw [← hv]
  have h1 := scaleU (X^4) (Y^4) 1 (X^4)
  have h2 := scaleU (Y^4) (X^4) (X^4) 1
  have h3 := scaleForm 10 10 (sym41 odd1 10) (X^4) (Y^4) 1 (X^4)
  have h4 := scaleForm 9 9 (sym41 odd3 9) (X^4) (Y^4) 1 (X^4)
  simp only [one_pow, mul_one, one_mul] at h1 h2 h3 h4
  simp only [P, P41, Ev, E41, Od, O41, one_pow, mul_one, one_mul, ← pow_mul,
    show 2*2 = (4:ℕ) by rfl] at hp
  rw [h1, h2]
  unfold W41 Z41 at *
  rw [h3, h4]
  generalize U (X^4) 1 (Y^4) 1 = a, U (Y^4) 1 (X^4) 1 = b,
    form 10 10 (sym41 odd1 10) (X^4) 1 (Y^4) 1 = w,
    form 9 9 (sym41 odd3 9) (X^4) 1 (Y^4) 1 = z at *
  let t := X^4*a^2 + Y^4*b^2 - 2*X^4*Y^4*w*z
  let s := w^2 + X^4*Y^4*z^2 - 2*a*b
  have h : t - X^2*Y^2*s = 0 := by
    unfold t s
    linear_combination (X^2*a + Y^2*b - X*Y*(w+X^2*Y^2*z))*hp
  calc
    _ = (X^4)^42 * (t + X^2*Y^2*s) * (t - X^2*Y^2*s) := by unfold t s; ring
    _ = 0 := by rw [h, mul_zero]

/- Theta duplication by the index-two change of lattice (m,n) ↦ (m+n,m-n). -/
private abbrev A := jacobiTheta
private def B (z : ℂ) := A (z+1)
private def C (z : ℂ) := A (z/4) - A z
private def F (z : ℂ) := C z / A z
private def qn (z : ℂ) (n : ℤ) := exp (pi * I * (n:ℂ)^2 * z)

private lemma hasA {z : ℂ} (hz : 0 < z.im) : HasSum (qn z) (A z) := by
  simpa only [jacobiTheta₂_term, mul_zero, zero_add, ← jacobiTheta_eq_jacobiTheta₂]
    using! hasSum_jacobiTheta₂_term 0 hz

private lemma qn_add (z : ℂ) (n : ℤ) :
    qn (z+1) n = qn z n * (if Even n then 1 else -1) := by
  unfold qn
  rw [mul_add, mul_one, exp_add, mul_comm _ ((n:ℂ)^2), ← Int.cast_pow, exp_int_mul,
    exp_pi_mul_I, neg_one_zpow_eq_ite]
  simp only [Int.even_pow' (by decide : 2 ≠ 0)]

private lemma evenA {z : ℂ} (hz : 0 < z.im) : A z + B z = 2*A (4*z) := by
  let e : ℤ → ℤ := fun n => 2*n
  have hi : Function.Injective e := by intro i j h; dsimp [e] at h; omega
  have h := (hasA hz).add (hasA (show 0 < (z+1).im by simpa))
  have hs : ∀ n ∉ Set.range e, qn z n + qn (z+1) n = 0 := by
    intro n hn
    have hn' : ¬ Even n := fun ⟨k,hk⟩ => hn ⟨k, by simp [e, two_mul, hk]⟩
    simp [qn_add, hn']
  have ht := (hi.hasSum_iff hs).mpr h
  refine ht.unique ?_
  convert (hasA (show 0 < (4*z).im by simpa using hz)).mul_left (2:ℂ) using 1 <;> try rfl
  funext n
  simp only [Function.comp_apply, e, qn_add, if_pos (even_two_mul n)]
  have hq : qn z (2*n) = qn (4*z) n := by unfold qn; push_cast; congr 1; ring
  rw [hq]; ring

private lemma hasAA {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun p : ℤ × ℤ => qn z p.1 * qn z p.2) (A z ^ 2) := by
  rw [sq]
  have h := (hasA hz).summable.norm
  exact (hasA hz).mul (hasA hz) (h.mul_norm h).of_norm

private lemma evenAA {z : ℂ} (hz : 0 < z.im) : A z^2 + B z^2 = 2*A (2*z)^2 := by
  let e : ℤ × ℤ → ℤ × ℤ := fun p => (p.1+p.2, p.1-p.2)
  have hi : Function.Injective e := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h; simp [e] at h ⊢; omega
  let f := fun p : ℤ × ℤ => qn z p.1 * qn z p.2 + qn (z+1) p.1 * qn (z+1) p.2
  have h : HasSum f (A z^2 + B z^2) :=
    (hasAA hz).add (hasAA (show 0 < (z+1).im by simpa))
  have hs : ∀ p ∉ Set.range e, f p = 0 := by
    rintro ⟨i,j⟩ hp
    have hn : ¬(Even i ↔ Even j) := by
      intro he
      simp only [Int.even_iff] at he
      exact hp ⟨((i+j)/2,(i-j)/2), by simp [e]; omega⟩
    simp only [f, qn_add]
    split_ifs <;> first | ring1 | tauto
  have ht := (hi.hasSum_iff hs).mpr h
  refine ht.unique ?_
  convert (hasAA (show 0 < (2*z).im by simpa using hz)).mul_left (2:ℂ) using 1 <;> try rfl
  funext p
  have he : Even (p.1+p.2) ↔ Even (p.1-p.2) := by simp [Int.even_iff]; omega
  have hq : qn z (p.1+p.2)*qn z (p.1-p.2) = qn (2*z) p.1 * qn (2*z) p.2 := by
    unfold qn; rw [← exp_add, ← exp_add]; push_cast; congr 1; ring
  simp only [Function.comp_apply, f, e, qn_add, he, ← hq]
  split <;> ring

private lemma halfA {z : ℂ} (hz : 0 < z.im) : A (z/2)^2 = A z^2 + C z^2 := by
  have hp : 0 < (z/4).im := by simp; positivity
  have h := evenAA hp
  have g := evenA hp
  rw [show 4*(z/4) = z by ring] at g
  rw [show 2*(z/4) = z/2 by ring, show B (z/4) = 2*A z - A (z/4) by linear_combination g] at h
  unfold C
  linear_combination -h/2

private lemma doubleA {z : ℂ} (hz : 0 < z.im) : A z^2 = A (2*z)^2 + C (2*z)^2 := by
  simpa only [show 2*z/2 = z by ring] using halfA (show 0 < (2*z).im by simpa using hz)

private lemma doubleC {z : ℂ} (hz : 0 < z.im) : C z^2 = 2*A (2*z)*C (2*z) := by
  have h : A (z/2) = A (2*z)+C (2*z) := by unfold C; rw [show 2*z/4 = z/2 by ring]; ring
  have g := halfA hz
  rw [h] at g
  linear_combination -g - doubleA hz

private lemma quartic {z : ℂ} (hz : 0 < z.im) : B z^4 = A z^4 - C z^4 := by
  have h : B z^2 = A (2*z)^2 - C (2*z)^2 := by linear_combination evenAA hz - doubleA hz
  rw [show B z^4 = (B z^2)^2 by ring, show A z^4 = (A z^2)^2 by ring,
    show C z^4 = (C z^2)^2 by ring, h, doubleA hz, doubleC hz]
  ring

private lemma invertA {z : ℂ} (hz : 0 < z.im) : A (-1/z)^2 = (-I*z)*A z^2 := by
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  have h := jacobiTheta₂_functional_equation 0 z
  simp only [sq, mul_zero, zero_div, exp_zero, mul_one, ← jacobiTheta_eq_jacobiTheta₂] at h
  have hs : ((-I*z)^(1/2:ℂ))^2 = -I*z := by
    rw [← cpow_mul_nat]; norm_num
  rw [show A z = _ from h, mul_pow, div_pow, one_pow, hs]
  field_simp

private lemma invertC {z : ℂ} (hz : 0 < z.im) : C (-1/z)^2 = (-I*z)*B z^2 := by
  have hp : 0 < (-1/z).im := by
    rw [neg_div, one_div, neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hz (Complex.normSq_pos.mpr (by intro h; simp [h] at hz))
  have g := halfA hp
  rw [show -1/z/2 = -1/(2*z) by ring, invertA (by simpa using hz : 0 < (2*z).im), invertA hz] at g
  linear_combination -g + I*z*evenAA hz

private abbrev cusp := comap im atTop
private def q (z : ℂ) := exp (pi * I * z)
private lemma qnorm (z : ℂ) : ‖q z‖ = Real.exp (-pi*z.im) := by
  simp [q, norm_exp]

private lemma large {p : ℂ → Prop} (h : ∀ᶠ z in cusp, p z) :
    ∃ b : ℝ, ∀ z : ℂ, b ≤ z.im → p z := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 (eventually_comap.1 h)
  exact ⟨b,fun z hz => hb _ hz z rfl⟩

private lemma cScale (n : ℕ) (hn : 0 < n) : Tendsto (fun z : ℂ => (n:ℂ)*z) cusp cusp := by
  apply tendsto_comap_iff.2
  simpa [Function.comp_def] using
    (tendsto_comap : Tendsto im cusp atTop).const_mul_atTop (show (0:ℝ) < n by positivity)

private lemma qlim : Tendsto q cusp (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [qnorm]
  exact Real.tendsto_exp_atBot.comp ((tendsto_comap : Tendsto im cusp atTop).const_mul_atTop_of_neg
    (neg_lt_zero.mpr Real.pi_pos))

private lemma Afirst : Tendsto (fun z => (A z-1) / q z) cusp (𝓝 2) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun z => 2 * ‖q z‖ / (1 - ‖q z‖)) cusp (𝓝 0) := by
    simpa using! ((tendsto_const_nhds (x := (2:ℝ))).mul qlim.norm).div
      (tendsto_const_nhds.sub qlim.norm) (by simp)
  refine squeeze_zero' (Eventually.of_forall fun z => norm_nonneg _) ?_ hlim
  filter_upwards [(tendsto_comap : Tendsto im cusp atTop).eventually (eventually_gt_atTop 0)] with z hz
  have hq : ‖q z‖ < 1 := by rw [qnorm, Real.exp_lt_one_iff]; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hz
  have ht := (hasSum_nat_add_iff' 1).mpr (hasSum_nat_jacobiTheta hz)
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, one_pow, mul_one] at ht
  have hh := (hasSum_geometric_of_lt_one (norm_nonneg _) hq).mul_left (‖q z‖^2)
  have he := ht.norm_le_of_bounded hh (by
    intro i
    have h := norm_exp_mul_sq_le hz ((i+1+1:ℕ):ℤ)
    rw [Int.natAbs_natCast, Int.cast_natCast] at h
    rw [← pow_add, Nat.add_comm 2 i, qnorm]
    simpa only [Nat.cast_add, Nat.cast_one] using h)
  have hn : q z ≠ 0 := exp_ne_zero _
  rw [show (A z-1)/q z-2 = 2*((A z-1)/2-q z)/q z by field_simp,
    norm_div, norm_mul, Complex.norm_two]
  change ‖(A z-1)/2-q z‖ ≤ _ at he
  calc
    _ ≤ 2*(‖q z‖^2 * (1-‖q z‖)⁻¹)/‖q z‖ := by gcongr
    _ = _ := by field_simp [sub_ne_zero.mpr hq.ne']

private lemma Alim : Tendsto A cusp (𝓝 1) := by
  have h := (Afirst.mul qlim).add (tendsto_const_nhds (x := (1:ℂ)))
  simp only [mul_zero, zero_add] at h
  exact h.congr (fun z => by rw [div_mul_cancel₀ _ (show q z ≠ 0 from exp_ne_zero _), sub_add_cancel])

private lemma Ane {z : ℂ} (hz : 0 < z.im) : A z ≠ 0 := by
  have hb : Tendsto B cusp (𝓝 1) := by
    apply Alim.comp (f := fun z => z+1)
    apply tendsto_comap_iff.2
    simpa [Function.comp_def] using (tendsto_comap : Tendsto im cusp atTop)
  obtain ⟨b,hb⟩ := large ((Alim.eventually_ne one_ne_zero).and (hb.eventually_ne one_ne_zero))
  have up : ∀ w : ℂ, 0 < w.im → A w * B w = 0 → A (2*w) * B (2*w) = 0 := by
    intro w hw h
    have e : B w^2 = A (2*w)^2 - C (2*w)^2 := by linear_combination evenAA hw - doubleA hw
    have g : B (2*w)^4 = 0 := by
      rw [quartic (show 0 < (2*w).im by simpa)]
      have hh := congrArg (fun a : ℂ => a^2) h
      simp only [mul_pow, doubleA hw, e, zero_pow (by decide : 2 ≠ 0)] at hh
      linear_combination hh
    rw [eq_zero_of_pow_eq_zero g, mul_zero]
  intro ha
  have hIm (n : ℕ) : (2^n*z).im = 2^n*z.im := by
    rw [show (2:ℂ)^n = ((2^n:ℝ):ℂ) by push_cast; rfl, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
  have h (n : ℕ) : A (2^n*z) * B (2^n*z) = 0 := by
    induction n with
    | zero => simp [ha]
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact up _ (by rw [hIm]; positivity) ih
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).atTop_mul_const hz).eventually
    (eventually_ge_atTop b) |>.exists
  obtain ⟨h1,h2⟩ := hb (2^n*z) (by rw [hIm]; exact hn)
  exact mul_ne_zero h1 h2 (h n)

private lemma Fdup {z : ℂ} (hz : 0 < z.im) :
    F z ^ 2 * (1 + F (2*z)^2) = 2*F (2*z) := by
  have h := Ane hz
  have g := Ane (show 0 < (2*z).im by simpa)
  unfold F
  rw [div_pow, div_pow, doubleC hz, show 1 + C (2*z)^2 / A (2*z)^2 =
    A z^2 / A (2*z)^2 by rw [doubleA hz, add_div, div_self (pow_ne_zero 2 g)]]
  field_simp

private def t (z : ℂ) := q (z/4)
private lemma tlim : Tendsto t cusp (𝓝 0) := by
  refine qlim.comp (f := fun z : ℂ => z/4) (tendsto_comap_iff.2 ?_)
  simpa [Function.comp_def] using (tendsto_comap : Tendsto im cusp atTop).atTop_div_const (by norm_num : (0:ℝ)<4)

private lemma Flim1 : Tendsto (fun z => F z / t z) cusp (𝓝 2) := by
  have h : Tendsto (fun z : ℂ => z/4) cusp cusp := by
    apply tendsto_comap_iff.2
    simpa [Function.comp_def] using (tendsto_comap : Tendsto im cusp atTop).atTop_div_const (by norm_num : (0:ℝ)<4)
  have g := ((Afirst.comp h).sub (Afirst.mul (tlim.pow 3))).div Alim one_ne_zero
  simp only [zero_pow (by decide : 3 ≠ 0), mul_zero, sub_zero, div_one] at g
  apply g.congr
  intro z
  have ht : q z = t z ^ 4 := by unfold t q; rw [← exp_nat_mul]; push_cast; congr 1; ring
  have hn : t z ≠ 0 := exp_ne_zero _
  simp only [Pi.div_apply, Function.comp_apply, F, C, ht, show q (z/4) = t z by rfl]
  rw [div_right_comm (A (z/4)-A z)]
  congr 1
  field_simp; ring

private lemma Flim : Tendsto F cusp (𝓝 0) := by
  have h := Flim1.mul tlim
  rw [mul_zero] at h
  exact h.congr (fun z => div_mul_cancel₀ _ (show t z ≠ 0 from exp_ne_zero _))

/- Divide by t^42 at the cusp. The two signs have limiting values 0
and 2^43. The duplication certificate then forces the first to vanish. -/
private def L (r a b : ℂ) :=
  let x := r*a
  let y := r^41*b
  a^42 + (r^40*b)^42 + a*b*(x*y^3*B41 (x^4) 1 (y^4) 1 +
    x^3*y*B41 (y^4) 1 (x^4) 1 + W41 (x^4) 1 (y^4) 1 +
    x^2*y^2*Z41 (x^4) 1 (y^4) 1)

private lemma Leq (r a b : ℂ) : r^42*L r a b = P (r*a) 1 (r^41*b) 1 := by
  simp only [L, P, P41, Ev, E41, U, U41, Od, O41, one_pow, ← pow_mul, show 2*2 = (4:ℕ) by rfl]
  ring

private lemma Lzero (a b : ℂ) : L 0 a b = a^42 + a*b*(-1099511627776) := by
  have h : W41 0 1 0 1 = -1099511627776 := by
    simp [W41, form, zero_pow_eq, mul_ite, show sym41 odd1 10 0 0 = -1099511627776 by decide]
  simp [L, h]

private def G (z : ℂ) := F (41*z)
private def N (z : ℂ) := P (F z) 1 (G z) 1 / t z^42
private def M (z : ℂ) := P (-F z) 1 (G z) 1 / t z^42
private def Rv (z : ℂ) := P 1 (F z) (G z) 1
private def D (z : ℂ) := ((1+F z^2)*(1+G z^2))^42

private lemma tpow (z : ℂ) (n : ℕ) : t ((n:ℂ)*z) = t z ^ n := by
  unfold t q; rw [← exp_nat_mul]; congr 1; ring

private lemma Glim : Tendsto G cusp (𝓝 0) := by
  simpa using! Flim.comp (cScale 41 (by decide))

private lemma limNM : Tendsto N cusp (𝓝 0) ∧ Tendsto M cusp (𝓝 (2^43)) := by
  have hg : Tendsto (fun z => G z / t z^41) cusp (𝓝 2) := by
    have h := Flim1.comp (cScale 41 (by decide))
    simp only [Function.comp_def, tpow] at h
    simpa [G] using h
  have hcont : Continuous (fun p : ℂ × ℂ × ℂ => L p.1 p.2.1 p.2.2) := by
    unfold L B41 W41 Z41 form; fun_prop
  have h (x : ℂ → ℂ) (a : ℂ) (ha : Tendsto (fun z => x z / t z) cusp (𝓝 a)) :
      Tendsto (fun z => P (x z) 1 (G z) 1 / t z^42) cusp (𝓝 (L 0 a 2)) := by
    apply (hcont.continuousAt.tendsto.comp (tlim.prodMk_nhds (ha.prodMk_nhds hg))).congr
    intro z
    have hn : t z ≠ 0 := exp_ne_zero _
    simp only [Function.comp_apply]
    rw [eq_div_iff (pow_ne_zero _ hn), mul_comm, Leq, mul_div_cancel₀ _ hn,
      mul_div_cancel₀ _ (pow_ne_zero _ hn)]
  constructor
  · have h' := h F 2 Flim1
    rw [Lzero, show (2:ℂ)^42 + 2*2*(-1099511627776) = 0 by norm_num] at h'
    exact h'
  · have h' := h (fun z => -F z) (-2) (by simpa [neg_div] using Flim1.neg)
    rw [Lzero, show (-2:ℂ)^42 + -2*2*(-1099511627776) = 2^43 by norm_num] at h'
    exact h'

private lemma limRD : Tendsto Rv cusp (𝓝 1) ∧ Tendsto D cusp (𝓝 1) := by
  have h : Continuous (fun p : ℂ × ℂ => P 1 p.1 p.2 1) := by
    unfold P P41 Ev E41 U U41 Od O41 B41 W41 Z41 form; fun_prop
  have e : P 1 0 0 1 = 1 := by simp [P, P41, Ev, E41, U, U41]
  constructor
  · have g := h.continuousAt.tendsto.comp (Flim.prodMk_nhds Glim)
    change Tendsto Rv cusp (𝓝 (P 1 0 0 1)) at g
    rw [e] at g
    exact g
  · simpa [D] using! (((tendsto_const_nhds (x := (1:ℂ))).add (Flim.pow 2)).mul
      ((tendsto_const_nhds (x := (1:ℂ))).add (Glim.pow 2))).pow 42

private lemma normStep (a b c d e r : ℂ) (h : d*a*b = 2^42*c*e) :
    a/r^42 * (d*(b/r^42)) = c/(r^2)^42 * (2^42*e) := by
  calc
    _ = d*a*b / (r^2)^42 := by ring
    _ = _ := by rw [h]; ring

private lemma stepN {z : ℂ} (hz : 0 < z.im) :
    N z * (D (2*z)*M z) = N (2*z) * (2^42 * Rv (2*z)) := by
  have h : G z^2 * (1+G (2*z)^2) = 2*G (2*z) := by
    unfold G; rw [show 41*(2*z) = 2*(41*z) by ring]
    exact Fdup (by simp; positivity)
  have ht : t (2*z) = t z ^ 2 := by simpa using tpow z 2
  unfold N D M Rv
  rw [ht]
  exact normStep _ _ _ _ _ _ (pDup _ _ _ _ (Fdup hz) h)

private lemma zeroNear : ∃ b : ℝ, ∀ z : ℂ, b < z.im → P (F z) 1 (G z) 1 = 0 := by
  have h2 : Tendsto (fun z : ℂ => 2*z) cusp cusp := by simpa using cScale 2 (by decide)
  have h := ((tendsto_const_nhds (x := (2:ℂ)^42)).mul (limRD.1.comp h2)).norm.eventually_lt
    (((limRD.2.comp h2).mul limNM.2).norm) (by norm_num [norm_pow, Complex.norm_two])
  obtain ⟨b,hb⟩ := large h
  refine ⟨max b 0, fun z hz => ?_⟩
  obtain ⟨hbz,hz⟩ := max_lt_iff.mp hz
  have hi (n : ℕ) : (2^n*z).im = 2^n*z.im := by
    rw [show (2:ℂ)^n = ((2^n:ℝ):ℂ) by push_cast; rfl, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
  have hs (n : ℕ) : ‖N z‖ ≤ ‖N (2^n*z)‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      apply ih.trans
      have ht : z.im ≤ (2^n*z).im := by rw [hi]; exact le_mul_of_one_le_left hz.le (one_le_pow₀ (by norm_num))
      have hg := hb _ (hbz.le.trans ht)
      simp only [Function.comp_apply] at hg
      have he := congrArg norm (stepN (hz.trans_le ht))
      rw [norm_mul, norm_mul (N _)] at he
      exact le_of_mul_le_mul_right (he.le.trans (mul_le_mul_of_nonneg_left hg.le (norm_nonneg _)))
        ((norm_nonneg _).trans_lt hg)
  have ht : Tendsto (fun n : ℕ => 2^n*z) atTop cusp := by
    apply tendsto_comap_iff.2
    simp only [Function.comp_def, hi]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).atTop_mul_const hz
  have hn := ge_of_tendsto (limNM.1.norm.comp ht) (Eventually.of_forall hs)
  rw [norm_zero] at hn
  exact (div_eq_zero_iff.mp (norm_le_zero_iff.mp hn)).resolve_right
    (pow_ne_zero _ (show t z ≠ 0 from exp_ne_zero _))

private lemma modular41 {z : ℂ} (hz : 0 < z.im) : P (F z) 1 (G z) 1 = 0 := by
  let S := {w : ℂ | 0 < w.im}
  have hd {w : ℂ} (hw : 0 < w.im) : DifferentiableAt ℂ F w := by
    have h := differentiableAt_jacobiTheta hw
    have hh : DifferentiableAt ℂ (fun v : ℂ => A (v/4)) w :=
      DifferentiableAt.comp (f := fun v : ℂ => v/4) (g := jacobiTheta) w
        (differentiableAt_jacobiTheta (show 0 < (w/4).im by simp; positivity)) (by fun_prop)
    exact (hh.sub h).div h (Ane hw)
  have ha : AnalyticOnNhd ℂ (fun w => P (F w) 1 (G w) 1) S := by
    apply DifferentiableOn.analyticOnNhd _ UpperHalfPlane.isOpen_upperHalfPlaneSet
    intro w hw
    change 0 < w.im at hw
    have hf := hd hw
    have hg : DifferentiableAt ℂ G w :=
      DifferentiableAt.comp (f := fun v : ℂ => 41*v) (g := F) w
        (hd (show 0 < (41*w).im by simp; positivity)) (by fun_prop)
    apply DifferentiableAt.differentiableWithinAt
    unfold P P41 Ev E41 U U41 Od O41 B41 W41 Z41 form
    fun_prop
  obtain ⟨b,hb⟩ := zeroNear
  let w := ((max b 0 + 1 : ℝ) : ℂ)*I
  have hw : max b 0 < w.im := by simp [w]
  exact ha.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => 0) (fun _ _ => analyticAt_const)
    (convex_halfSpace_gt imLm.isLinear 0).isPreconnected (show w ∈ S from (max_lt_iff.mp hw).2)
    ((continuous_im.continuousAt.eventually (lt_mem_nhds (max_lt_iff.mp hw).1)).mono hb) hz

/- Specialize at z = (1 + i√163)/2. Here 41(-1/z) = z-1. -/
private lemma factorScale (g h r : ℂ) :
    factors Int.cast (r*g) (r*h) = r^14 * factors Int.cast g h := by
  unfold factors
  push_cast
  ring

private lemma cm41 {z : ℂ} (hz : 0 < z.im) (he : 41*(-1/z) = z-1) :
    let u := B z^4 / A z^4
    factors Int.cast ((u*(u-1)+1)^3) (u^2*(u-1)^2) = 0 := by
  have hw : 0 < (-1/z).im := by
    rw [neg_div, one_div, neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hz (Complex.normSq_pos.mpr (by intro h; simp [h] at hz))
  have hna := Ane hz
  have hnb : B z ≠ 0 := Ane (by simpa : 0 < (z+1).im)
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  have hx : F (-1/z)^4 = B z^4 / A z^4 := by
    rw [show F (-1/z)^4 = (F (-1/z)^2)^2 by ring, F, div_pow, invertA hz, invertC hz]
    field_simp
  have hy : G (-1/z)^4 = 1 - A z^4 / B z^4 := by
    have ha : A (z-1) = B z := by
      unfold B
      rw [show z+1 = 2+(z-1) by ring, show A (2+(z-1)) = A (z-1) from jacobiTheta_two_add _]
    have hb : B (z-1) = A z := by simp [B]
    have hq := quartic (show 0 < (z-1).im by simpa)
    rw [ha,hb] at hq
    rw [G, he, F, div_pow, ha, show C (z-1)^4 = B z^4 - A z^4 by linear_combination hq,
      sub_div, div_self (pow_ne_zero _ hnb)]
  dsimp only
  rw [← hx]
  apply pCM _ _ (modular41 hw)
  rw [hx, hy]; field_simp

private lemma cmToAlpha {z a : ℂ} (hz : 0 < z.im) (he : 41*(-1/z) = z-1)
    (ha : B (2*z)^4 * (1-a) = A (2*z)^4) :
    factors Int.cast ((1-16*(a*(1-a)))^3) (-16*(a*(1-a))) = 0 := by
  let s := C (2*z)^2 / A (2*z)^2
  let u := B z^4 / A z^4
  have hp : 0 < (2*z).im := by simpa
  have hn := Ane hp
  have hn' := Ane hz
  have hs : s^2*(1-a) = -a := by
    unfold s
    rw [div_pow, ← pow_mul, ← pow_mul]
    rw [quartic hp] at ha
    field_simp
    linear_combination -ha
  have hu : u*(1+s)^2 = (1-s)^2 := by
    have h1 : 1+s = A z^2/A (2*z)^2 := by
      unfold s; rw [doubleA hz, add_div, div_self (pow_ne_zero _ hn)]
    have h2 : 1-s = B z^2/A (2*z)^2 := by
      have h : B z^2 = A (2*z)^2 - C (2*z)^2 := by linear_combination evenAA hz - doubleA hz
      unfold s; rw [h, sub_div, div_self (pow_ne_zero _ hn)]
    rw [h1,h2]
    unfold u
    field_simp
  have hg : (1+s)^4*(u*(u-1)+1) = 1+14*s^2+(s^2)^2 := by
    linear_combination ((u-1)*(1+s)^2 + (1-s)^2)*hu
  have hh : (1+s)^12*(u^2*(u-1)^2) = 16*s^2*(1-s^2)^4 := by
    calc
      _ = ((1+s)^2 * (u*(1+s)^2) * (u*(1+s)^2 - (1+s)^2))^2 := by ring
      _ = _ := by rw [hu]; ring
  let r := (1+s)^12*(1-a)^6
  have eg : r*((u*(u-1)+1)^3) = (1-16*(a*(1-a)))^3 := by
    calc
      _ = ((1+s)^4*(u*(u-1)+1)*(1-a)^2)^3 := by unfold r; ring
      _ = _ := by
        rw [hg]; congr 1
        linear_combination (s^2*(1-a) - a + 14*(1-a))*hs
  have eh : r*(u^2*(u-1)^2) = -16*(a*(1-a)) := by
    unfold r
    rw [mul_right_comm, hh]
    calc
      _ = 16*(s^2*(1-a)) * ((1-s^2)*(1-a))^4 * (1-a) := by ring
      _ = _ := by rw [hs, show (1-s^2)*(1-a) = 1 by linear_combination -hs]; ring
  rw [← eg, ← eh, factorScale, cm41 hz he, mul_zero]

private def tau := (1 + (Real.sqrt 163 : ℂ)*I)/2
private def nome := Real.exp (-(pi*Real.sqrt 163))
private lemma tau_pos : 0 < tau.im := by simp [tau]
private lemma tau_eq : 41*(-1/tau) = tau-1 := by
  have hn : tau ≠ 0 := by intro h; have := tau_pos; simp [h] at this
  field_simp
  have hs : (Real.sqrt 163 : ℂ)^2 = 163 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  unfold tau
  ring_nf
  rw [hs, I_sq]; ring

private lemma phiA (z : ℂ) : thetaPhi (q z) = A z := by
  unfold thetaPhi A jacobiTheta q
  refine tsum_congr fun n => ?_
  have h : ((n.natAbs^2:ℕ):ℂ) = (n:ℂ)^2 := by
    rw [← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq, Int.cast_pow]
  rw [← exp_nat_mul, h]; congr 1; ring

private lemma qI : q ((Real.sqrt 163 : ℂ)*I) = (nome:ℂ) := by
  unfold nome q
  rw [ofReal_exp]; push_cast; congr 1
  linear_combination pi*(Real.sqrt 163:ℂ)*I_sq

private lemma phiPair :
    A (2*tau) = thetaPhi (-(nome:ℂ)) ∧ B (2*tau) = thetaPhi (nome:ℂ) := by
  let w := (Real.sqrt 163 : ℂ)*I
  have h : 2*tau = w+1 := by unfold tau w; ring
  have hw : q w = (nome:ℂ) := qI
  have hq : q (w+1) = -(nome:ℂ) := by
    unfold q at *
    rw [mul_add, mul_one, exp_add, exp_pi_mul_I, hw]; ring
  rw [h, B, show w+1+1 = 2+w by ring, show A (2+w) = A w from jacobiTheta_two_add _, ← hq, ← hw]
  exact ⟨(phiA _).symm, (phiA _).symm⟩

private lemma realPhi (r : ℝ) : ∃ x : ℝ, thetaPhi (r:ℂ) = (x:ℂ) := by
  refine ⟨∑' n : ℤ, r^(n.natAbs^2), ?_⟩
  simp only [thetaPhi, ofReal_tsum, ofReal_pow]

/- The estimate is used only to separate the linear factor, never to
infer an exact value by rounding. -/
private lemma nome_small : nome < 1/200000000000000000 := by
  have hs : 12.75 < Real.sqrt 163 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hp : 40 < pi * Real.sqrt 163 := by
    nlinarith [Real.pi_gt_d2]
  have he : 200000000000000000 < Real.exp (pi * Real.sqrt 163) := by
    calc
      _ < (2.71:ℝ)^40 := by norm_num
      _ ≤ (Real.exp 1)^40 := by gcongr; linarith [Real.exp_one_gt_d9]
      _ = Real.exp 40 := by rw [← Real.exp_nat_mul]; norm_num
      _ < _ := Real.exp_lt_exp.mpr hp
  rw [nome, Real.exp_neg, ← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) he

private lemma thetaBound {w : ℂ} {x : ℝ} (hw : w.im = Real.sqrt 163) (hx : A w = (x:ℂ)) :
    1 - 11/10^18 < x ∧ x < 1 + 11/10^18 := by
  have h := norm_jacobiTheta_sub_one_le (show 0 < w.im by rw [hw]; positivity)
  change ‖A w-1‖ ≤ _ at h
  rw [hx, hw, neg_mul, ← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  change |x-1| ≤ 2/(1-nome)*nome at h
  have hn := nome_small
  have ht : |x-1| < 11/10^18 := by
    refine h.trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < 1-nome)]
    linarith
  obtain ⟨h1,h2⟩ := abs_lt.mp ht
  constructor <;> linarith

private lemma alphaData :
    let a := ch34SingularAlpha 163
    |a| < 1/10^16 ∧ B (2*tau)^4 * (1-(a:ℂ)) = A (2*tau)^4 := by
  obtain ⟨x,hx⟩ := realPhi (-nome)
  obtain ⟨y,hy⟩ := realPhi nome
  rw [ofReal_neg] at hx
  have hx' := phiPair.1.trans hx
  have hy' := phiPair.2.trans hy
  have hi : (2*tau).im = Real.sqrt 163 := by simp [tau]; ring
  obtain ⟨hx1,hx2⟩ := thetaBound hi hx'
  obtain ⟨hy1,hy2⟩ := thetaBound (show (2*tau+1).im = Real.sqrt 163 by simpa using hi) hy'
  have hny : 0 < y := by linarith
  have h : ch34SingularAlpha 163 = 1-x^4/y^4 := by
    change 1 - (thetaPhi (-(nome:ℂ))^4 / thetaPhi (nome:ℂ)^4).re = _
    rw [hx,hy, ← ofReal_pow, ← ofReal_pow, ← ofReal_div, ofReal_re]
  dsimp only
  rw [h]
  constructor
  · have hx0 : 0 < x := by linarith
    have h1 := pow_le_pow_left₀ (by norm_num) hx1.le 4
    have h2 := pow_le_pow_left₀ hx0.le hx2.le 4
    have h3 := pow_le_pow_left₀ (by norm_num) hy1.le 4
    have h4 := pow_le_pow_left₀ hny.le hy2.le 4
    rw [abs_lt, lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', sub_lt_comm]
    rw [div_lt_iff₀ (by positivity), lt_div_iff₀ (by positivity)]
    constructor <;> linarith
  · rw [hx', hy']
    push_cast
    have hn : (y:ℂ) ≠ 0 := by exact_mod_cast hny.ne'
    field_simp
    ring

private lemma isolate (v : ℝ) (hv : |v| < 2/10^15) (hf : factors Int.cast 1 v = 0) :
    1 + 1025536768128000*v = 0 := by
  have h (n : ℕ) : -(2/10^15)^n ≤ v^n ∧ v^n ≤ (2/10^15)^n := by
    rw [← abs_le, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hv.le _
  obtain ⟨h1,h1'⟩ := abs_lt.mp hv
  obtain ⟨h2,h2'⟩ := h 2
  obtain ⟨h3,h3'⟩ := h 3
  obtain ⟨h4,h4'⟩ := h 4
  norm_num [factors, mul_eq_zero] at hf
  rcases hf with ((((ha|ha)|ha)|ha)|ha)|ha <;> linarith

private lemma evaluate (p : ℝ) (hp : |p| < 11/10^17)
    (hf : factors Int.cast ((1-16*(p:ℂ))^3) (-16*(p:ℂ)) = 0) :
    (1-16*p)^3 = 1025536768128000 * (16*p) := by
  let g := (1-16*p)^3
  have hg : 0.99 < g := by
    have h : 0.999 < 1-16*p := by linarith [(abs_lt.mp hp).2]
    exact lt_of_lt_of_le (by norm_num : (0.99:ℝ) < 0.999^3) (pow_le_pow_left₀ (by norm_num) h.le _)
  have hg' : 0 < g := by linarith
  let v := -16*p/g
  have hv : |v| < 2/10^15 := by
    unfold v
    rw [abs_div, abs_mul, abs_of_pos hg', div_lt_iff₀ hg']
    norm_num
    linarith
  have hh : factors Int.cast 1 v = 0 := by
    have hgc : (g:ℂ) ≠ 0 := by exact_mod_cast hg'.ne'
    have he : (g:ℂ)*(v:ℂ) = -16*(p:ℂ) := by unfold v; push_cast; field_simp
    have h := factorScale 1 (v:ℂ) g
    have he' : (g:ℂ) = (1-16*(p:ℂ))^3 := by unfold g; push_cast; rfl
    rw [mul_one, he, he', hf, ← he'] at h
    have hh := (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hgc)
    apply ofReal_injective
    unfold factors at hh ⊢
    push_cast at hh ⊢
    exact hh
  have ha := isolate v hv hh
  unfold v at ha
  field_simp at ha
  change g = _
  linear_combination ha

theorem solution:
    (ch34InvariantJ (163 : ℝ)) =
      (20010 : ℝ) := by
  let a := ch34SingularAlpha 163
  let p := a*(1-a)
  obtain ⟨ha,hb⟩ := alphaData
  have hp : |p| < 11/10^17 := by
    rw [show p = a*(1-a) by rfl, abs_mul]
    have h : |1-a| < 1.1 := by
      rw [abs_lt]
      change |a| < _ at ha
      obtain ⟨h1,h2⟩ := abs_lt.mp ha
      constructor <;> linarith
    calc
      |a| * |1-a| < (1:ℝ)/10^16 * 1.1 :=
        (mul_le_mul_of_nonneg_right ha.le (abs_nonneg _)).trans_lt (mul_lt_mul_of_pos_left h (by norm_num))
      _ = 11/10^17 := by norm_num
  have hf := cmToAlpha tau_pos tau_eq hb
  have he := evaluate p hp (by simpa [p,a] using hf)
  have hp' : 0 < p := by
    have h : 0 < 1-16*p := by linarith [(abs_lt.mp hp).2]
    linarith [pow_pos h 3]
  change (1-16*p)/(8*(4*p)^((1:ℝ)/3)) = 20010
  rw [div_eq_iff (by positivity)]
  rw [← (show Odd 3 by decide).pow_inj]
  rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast (by positivity)]
  norm_num
  linarith only [he]
