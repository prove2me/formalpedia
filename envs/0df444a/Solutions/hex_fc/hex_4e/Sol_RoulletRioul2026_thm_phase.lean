-- Prove2me | solution 1 for RoulletRioul2026.thm_phase
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T03:37:50.231624+00:00
-- url     : https://prove2.me/submissions/3079e7ed-f6e0-4dd4-8696-f49531184d3c

import Definitions.hex_35.hex_c9.Def_RoulletRioul2026_Defs
import Mathlib

open Real Set Filter Topology RoulletRioul2026
noncomputable section
namespace Ternary

lemma sum3 (f : ZMod 3 → ℝ) : ∑ j, f j = f 0 + f 1 + f 2 := by
  have e : (Finset.univ : Finset (ZMod 3)) = {0,1,2} := by decide
  rw [e]
  simp [show (1 : ZMod 3) ≠ 2 by decide, show (0 : ZMod 3) ≠ 2 by decide, add_assoc]

open Filter Topology
def p (x : ℝ) := (1+2*x)/3
def q (x : ℝ) := (1-x)/3
def f (x : ℝ) := (2/3)*(log (q x) - log (p x))

lemma dp (x : ℝ) : HasDerivAt p (2/3) x := by
  simpa [p] using! (((hasDerivAt_id' x).const_mul 2).const_add 1).div_const 3

lemma dq (x : ℝ) : HasDerivAt q (-1/3) x := by
  simpa [q] using! ((hasDerivAt_id' x).const_sub 1).div_const 3

abbrev V := ZMod 3 → ℝ
abbrev Prob (P : V) := P ∈ stdSimplex ℝ (ZMod 3)
def dist2 (P : V) := ∑ j, (P j - 1/3)^2
lemma nn (P : V) : 0 ≤ dist2 P := Finset.sum_nonneg fun _ _ => sq_nonneg _
lemma component (P : V) (j : ZMod 3) : (P j - 1/3)^2 ≤ dist2 P :=
  Finset.single_le_sum (f := fun k => (P k - 1/3)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

lemma coarse (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    (p-1/3)^2 / 4 ≤ p * log 3 - (p-1/3) - negMulLog p := by
  rcases hp.eq_or_lt with h|h
  · rw [← h, negMulLog_zero]; norm_num
  let m := (p + 1/3)/2
  have hm : 0 < m := by unfold m; positivity
  have a := log_le_sub_one_of_pos (show 0 < (1/3:ℝ)/m by positivity)
  have b := log_le_sub_one_of_pos (show 0 < m/p by positivity)
  rw [log_div (by norm_num) hm.ne',log_div (by norm_num) (by norm_num),log_one] at a
  rw [log_div hm.ne' h.ne'] at b
  have e : p * ((1/3)/m - 1 + (m/p - 1)) = 1/3 - p - (p-1/3)^2/(4*m) := by
    field_simp
    unfold m
    ring
  have u := mul_le_mul_of_nonneg_left (add_le_add a b) hp
  rw [e] at u
  have w : (p-1/3)^2 / 4 ≤ (p-1/3)^2/(4*m) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by unfold m; linarith)
  rw [negMulLog_eq_neg]
  linarith

def gap (p : ℝ) := p * log 3 - (p - 1/3) - negMulLog p

lemma sumgap {P : V} (h : Prob P) : ∑ j, gap (P j) = log 3 - ent P := by
  have hs : ∑ j, P j = 1 := h.2
  simp only [gap,Finset.sum_sub_distrib, ← Finset.sum_mul, hs, ent]
  norm_num [ZMod.card]

lemma global_bound {P : V} (h : Prob P) : dist2 P ≤ 4 * (log 3 - ent P) := by
  rw [← sumgap h, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by
    unfold gap
    linarith [coarse (P j) (h.1 j) (stdSimplex.le_one ⟨P,h⟩ j)]

lemma symLaw {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : Prob (symDist t) := by
  constructor
  · intro j
    unfold symDist
    split <;> linarith [ht.1, ht.2]
  · rw [sum3]
    simp [symDist,show (2:ZMod 3) ≠ 0 by decide]
    ring

lemma evalH (t : ℝ) : ent (symDist t) =
    negMulLog ((1+2*t)/3) + negMulLog ((1-t)/3) + negMulLog ((1-t)/3) := by
  rw [ent,sum3]
  simp [symDist,show (2:ZMod 3) ≠ 0 by decide]

lemma unif : ent (symDist 0) = log 3 := by
  rw [evalH]
  simp [negMulLog_eq_neg]
  ring

lemma attain {x : ℝ} (h : x ∈ Icc 0 (log 3)) : ∃ p, Prob p ∧ ent p = x := by
  have hc : Continuous (fun t => ent (symDist t)) := by
    simp_rw [evalH]
    fun_prop
  have e : ent (symDist 1) = 0 := by rw [evalH]; norm_num [negMulLog_eq_neg]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num)
    hc.continuousOn (show x ∈ Icc (ent (symDist 1)) (ent (symDist 0)) by rwa [e,unif])
  exact ⟨symDist t,symLaw ht,he⟩

lemma ep (x : ℝ) : phi3 x = negMulLog (p x) + negMulLog (q x) + negMulLog (q x) := evalH x
lemma cp : Continuous phi3 := by
  have e : phi3 = fun x => negMulLog (p x) + negMulLog (q x) + negMulLog (q x) := funext ep
  rw [e]
  unfold p q
  fun_prop

lemma pp {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : 0 < p x := by unfold p; linarith [hx.1]
lemma pq {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : 0 < q x := by unfold q; linarith [hx.2]

lemma dp3 {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : deriv phi3 x = f x := by
  have e : phi3 = fun x => negMulLog (p x) + negMulLog (q x) + negMulLog (q x) := funext ep
  have a := (hasDerivAt_negMulLog (pp hx).ne').comp x (dp x)
  have b := (hasDerivAt_negMulLog (pq hx).ne').comp x (dq x)
  rw [e]
  exact ((a.add b).add b).deriv.trans (by unfold f; ring)

lemma dn {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : deriv phi3 x < 0 := by
  rw [dp3 hx,f]
  exact mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr (log_lt_log (pq hx)
    (by unfold p q; linarith [hx.1])))

lemma anti3 : StrictAntiOn phi3 (Icc 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) cp.continuousOn
  rw [interior_Icc]
  exact fun _ hx => dn hx

lemma vals (a t : ℝ) :
    cosPert a t 0 = a * cos t ∧
    cosPert a t 1 = -(a * cos t)/2 - √3 / 2 * (a * sin t) ∧
    cosPert a t 2 = -(a * cos t)/2 + √3 / 2 * (a * sin t) := by
  have v : (2 : ZMod 3).val = 2 := by decide
  have c : cos (2 * π / 3) = -(1/2) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  have s : sin (2 * π / 3) = √3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]
  simp only [cosPert, ZMod.val_zero, ZMod.val_one, v, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, mul_zero, zero_div, zero_add, mul_one]
  refine ⟨trivial, ?_, ?_⟩
  · rw [cos_add, c, s]; ring
  · rw [show 2 * π * 2 / 3 = 2 * π - 2 * π / 3 by ring, cos_add, cos_two_pi_sub,
        sin_two_pi_sub, c, s]
    ring

def line (l x t : ℝ) := l + t*(x-l)
def tangent (l : ℝ) := -log l - 1
def remE (l x t : ℝ) := negMulLog (line l x t) - negMulLog l - t * ((x-l)*tangent l)
def derE (l x t : ℝ) := tangent (line l x t)*(x-l) - (x-l)*tangent l
abbrev B := Icc (1/6:ℝ) (1/2)
abbrev UnitI := Icc (0:ℝ) 1

lemma seg {l x t : ℝ} (hl : l ∈ B) (hx : x ∈ B) (ht : t ∈ UnitI) :
    line l x t ∈ B := by
  rw [line,show l+t*(x-l) = (1-t) • l + t • x by simp;ring]
  exact convex_Icc _ _ hl hx (sub_nonneg.mpr ht.2) ht.1 (by ring)

lemma dl (l x t : ℝ) : HasDerivAt (line l x) (x-l) t := by
  simpa only [one_mul] using! (((hasDerivAt_id' t).mul_const (x-l)).const_add l)

lemma drem {l x t : ℝ} (hp : 0 < line l x t) : HasDerivAt (remE l x) (derE l x t) t := by
  have h := (((hasDerivAt_negMulLog hp.ne').comp t (dl l x t)).sub_const (negMulLog l)).sub
    ((hasDerivAt_id' t).mul_const ((x-l)*tangent l))
  rw [one_mul] at h
  exact h

lemma dder {l x t : ℝ} (hp : 0 < line l x t) :
    HasDerivAt (derE l x) (-(x-l)^2 / line l x t) t := by
  have h := (((((dl l x t).log hp.ne').neg.sub_const 1).mul_const (x-l)).sub_const
    ((x-l)*tangent l))
  convert h using 1 <;> try rfl
  ring

lemma cmp {u v a b : ℝ → ℝ} (hu : ∀ t ∈ UnitI, HasDerivAt u (a t) t)
    (hv : ∀ t ∈ UnitI, HasDerivAt v (b t) t)
    (he : u 0 ≤ v 0) (hd : ∀ t ∈ UnitI, a t ≤ b t) (t : ℝ) (ht : t ∈ UnitI) : u t ≤ v t := by
  have h : ∀ t ∈ UnitI, HasDerivAt (v-u) (b t-a t) t := fun t h => (hv t h).sub (hu t h)
  have m : MonotoneOn (v-u) UnitI := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun _ ht => (h _ ht).continuousAt.continuousWithinAt)
      (fun _ ht => (h _ (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro y hy
    rw [(h _ (interior_subset hy)).deriv]
    exact sub_nonneg.mpr (hd _ (interior_subset hy))
  exact sub_nonneg.mp ((sub_nonneg.mpr he).trans (m (left_mem_Icc.mpr zero_le_one) ht ht.1))

lemma sandwich {u a b : ℝ → ℝ} (hu : ∀ t ∈ UnitI, HasDerivAt u (a t) t)
    (ha : ∀ t ∈ UnitI, HasDerivAt a (b t) t) (h0 : u 0 = 0) (ha0 : a 0 = 0)
    {m M : ℝ} (hb : ∀ t ∈ UnitI, m*t ≤ b t ∧ b t ≤ M*t) :
    m/6 ≤ u 1 ∧ u 1 ≤ M/6 := by
  have hh : ∀ c t : ℝ, HasDerivAt (fun x => c/6*x^3) (c/2*t^2) t := by
    intro c t
    convert ((hasDerivAt_pow 3 t).const_mul (c/6)) using 1 <;> try rfl
    norm_num <;> ring
  have hh' : ∀ c t : ℝ, HasDerivAt (fun x => c/2*x^2) (c*t) t := by
    intro c t
    convert ((hasDerivAt_pow 2 t).const_mul (c/2)) using 1 <;> try rfl
    norm_num <;> ring
  have lo := cmp (fun t _ => hh' m t) ha (by simp [ha0]) (fun t ht => (hb t ht).1)
  have hi := cmp ha (fun t _ => hh' M t) (by simp [ha0]) (fun t ht => (hb t ht).2)
  have one : (1:ℝ) ∈ UnitI := right_mem_Icc.mpr zero_le_one
  simpa using And.intro (cmp (fun t _ => hh m t) hu (by simp [h0]) lo 1 one)
    (cmp hu (fun t _ => hh M t) (by simp [h0]) hi 1 one)

def model (l h x : ℝ) :=
  negMulLog l + (x-l)*tangent l + (x-l)^2*(remE l h 1 / (h-l)^2)
def loss (l h x : ℝ) := (x-l)^2*(h-x)

lemma quad {l h x : ℝ} (hl : l ∈ B) (hh : h ∈ B) (hx : x ∈ B)
    (hlt : l < h) (hle : x ≤ h) :
    loss l h x / 6 ≤ model l h x - negMulLog x ∧
    model l h x - negMulLog x ≤ 6*loss l h x := by
  let w := (x-l)^2*(h-l)^2*(h-x)
  let u := fun t => (x-l)^2*remE l h t - (h-l)^2*remE l x t
  let a := fun t => (x-l)^2*derE l h t - (h-l)^2*derE l x t
  let b := fun t => w*t/(line l x t * line l h t)
  have pos : ∀ y ∈ B, ∀ t ∈ UnitI, 0 < line l y t :=
    fun y hy t ht => lt_of_lt_of_le (by norm_num) (seg hl hy ht).1
  have du : ∀ t ∈ UnitI, HasDerivAt u (a t) t := fun t ht =>
    ((drem (pos h hh t ht)).const_mul _).sub ((drem (pos x hx t ht)).const_mul _)
  have da : ∀ t ∈ UnitI, HasDerivAt a (b t) t := by
    intro t ht
    have v := pos h hh t ht
    have z := pos x hx t ht
    convert ((dder v).const_mul ((x-l)^2)).sub ((dder z).const_mul ((h-l)^2)) using 1 <;> try rfl
    unfold b w
    field_simp
    unfold line
    ring
  have db : ∀ t ∈ UnitI, w*t ≤ b t ∧ b t ≤ 36*w*t := by
    intro t ht
    have e := seg hl hx ht
    have d := seg hl hh ht
    have v := pos h hh t ht
    have z := pos x hx t ht
    have wn : 0 ≤ w*t := mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hle)) ht.1
    have bp := mul_pos z v
    unfold b
    rw [le_div_iff₀ bp,div_le_iff₀ bp]
    constructor
    · exact mul_le_of_le_one_right wn ((mul_le_mul e.2 d.2 v.le (by norm_num)).trans (by norm_num))
    · have low := mul_le_mul e.1 d.1 (by norm_num) z.le
      linarith [mul_le_mul_of_nonneg_left low wn]
  have s := sandwich du da (by simp [u,remE,line]) (by simp [a,derE,line]; ring) db
  have ne := (sub_pos.mpr hlt).ne'
  have e : (h-l)^2*(model l h x - negMulLog x) = u 1 := by
    unfold model u
    field_simp
    simp only [remE,line,one_mul,add_sub_cancel]
    ring
  have hw : (h-l)^2*loss l h x = w := by unfold loss w;ring
  have hp := sq_pos_of_ne_zero ne
  constructor
  · apply le_of_mul_le_mul_left _ hp
    rw [e,← mul_div_assoc,hw]
    exact s.1
  · apply le_of_mul_le_mul_left _ hp
    rw [e,mul_left_comm,hw]
    linarith [s.2]

def wave (s t : ℝ) : V := unif3 + cosPert (2*s/3) t
def pen (t : ℝ) := 1 - cos (3*t)
lemma pen_nn (t : ℝ) : 0 ≤ pen t := sub_nonneg.mpr (cos_le_one _)

lemma mom1 (s t : ℝ) : ∑ i, (wave s t i - q s) = s := by
  rw [sum3]
  simp only [wave,Pi.add_apply,unif3,(vals _ _).1,(vals _ _).2.1,(vals _ _).2.2,q]
  ring

lemma mom2 (s t : ℝ) : ∑ i, (wave s t i - q s)^2 = s^2 := by
  rw [sum3]
  simp only [wave,Pi.add_apply,unif3,(vals _ _).1,(vals _ _).2.1,(vals _ _).2.2,q]
  linear_combination 2/3*s^2 * (sin_sq_add_cos_sq t) +
    2/9*s^2*sin t^2 * (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))

lemma sizeW (s t : ℝ) : dist2 (wave s t) = 2/3*s^2 := by
  rw [dist2,sum3]
  simp only [wave,Pi.add_apply,unif3,(vals _ _).1,(vals _ _).2.1,(vals _ _).2.2]
  linear_combination 2/3*s^2 * (sin_sq_add_cos_sq t) +
    2/9*s^2*sin t^2 * (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))

lemma mom3 (s t : ℝ) : ∑ i, loss (q s) (p s) (wave s t i) = 2/9*s^3*pen t := by
  rw [sum3,pen,cos_three_mul]
  simp only [wave,Pi.add_apply,unif3,(vals _ _).1,(vals _ _).2.1,(vals _ _).2.2,loss,p,q]
  linear_combination 2/3*s^3*cos t * (sin_sq_add_cos_sq t) +
    2/9*s^3*cos t*sin t^2 * (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))

lemma total (s t : ℝ) (hs : 0 < s) :
    (∑ i, model (q s) (p s) (wave s t i)) = phi3 s := by
  have h : p s - q s = s := by unfold p q; ring
  simp only [model, Finset.sum_add_distrib, ← Finset.sum_mul,mom1,mom2,h,Finset.sum_const,
    Finset.card_univ,ZMod.card,nsmul_eq_mul]
  rw [mul_div_cancel₀ _ (pow_ne_zero 2 hs.ne'),ep]
  simp [remE,line,h,show q s+s=p s by linarith]
  <;> ring

lemma angle {s : ℝ} (t : ℝ) (hs : 0 < s) (hu : s ≤ 1/4) :
    s^3*pen t/27 ≤ phi3 s - ent (wave s t) ∧
    phi3 s - ent (wave s t) ≤ 4/3*s^3*pen t := by
  have l : q s ∈ B := by unfold q; constructor <;> linarith
  have h : p s ∈ B := by unfold p; constructor <;> linarith
  have v : q s < p s := by unfold p q; linarith
  have e : ∀ i, wave s t i ∈ B ∧ wave s t i ≤ p s := by
    intro i
    have hc := abs_le.mp (abs_cos_le_one (2*π*i.val/3+t))
    have lo := mul_le_mul_of_nonneg_left hc.1 (show 0 ≤ 2*s/3 by positivity)
    have hi := mul_le_mul_of_nonneg_left hc.2 (show 0 ≤ 2*s/3 by positivity)
    simp only [wave,Pi.add_apply,unif3,cosPert,p]
    exact ⟨⟨by linarith,by linarith⟩,by linarith⟩
  have a := Finset.sum_le_sum (s := Finset.univ) fun i _ => (quad l h (e i).1 v (e i).2).1
  have b := Finset.sum_le_sum (s := Finset.univ) fun i _ => (quad l h (e i).1 v (e i).2).2
  rw [← Finset.sum_div,mom3,Finset.sum_sub_distrib,total s t hs] at a
  rw [← Finset.mul_sum,mom3,Finset.sum_sub_distrib,total s t hs] at b
  unfold ent
  constructor <;> linarith

lemma slope {x : ℝ} (hx : 0 < x) (hu : x ≤ 1/2) :
    -4*x ≤ deriv phi3 x ∧ deriv phi3 x ≤ -x := by
  have mem : x ∈ Ioo (0:ℝ) 1 := ⟨hx,by linarith⟩
  have hp := pp mem
  have hq := pq mem
  have a := log_le_sub_one_of_pos (div_pos hp hq)
  have b := log_le_sub_one_of_pos (div_pos hq hp)
  rw [log_div hp.ne' hq.ne'] at a
  rw [log_div hq.ne' hp.ne'] at b
  have u : p x / q x ≤ 1+6*x := by
    rw [div_le_iff₀ hq]
    unfold p q
    nlinarith
  have v : q x / p x ≤ 1-3/2*x := by
    rw [div_le_iff₀ hp]
    unfold p q
    nlinarith
  rw [dp3 mem,f]
  constructor <;> linarith

lemma radial {x y : ℝ} (hx : 0 < x) (h : x ≤ y) (hy : y ≤ 1/2) :
    (y^2-x^2)/2 ≤ phi3 x - phi3 y ∧ phi3 x - phi3 y ≤ 2*(y^2-x^2) := by
  have hp : ∀ z ∈ Icc x y, 0 < z ∧ z ≤ 1/2 := fun _ hz => ⟨hx.trans_le hz.1,hz.2.trans hy⟩
  let F := fun c z : ℝ => phi3 z + c*z^2
  have d : ∀ c z, z ∈ Icc x y → HasDerivAt (F c) (deriv phi3 z + c*(2*z)) z := by
    intro c z hz
    have a := dn (x := z) ⟨(hp z hz).1,by linarith [(hp z hz).2]⟩
    have j := (differentiableAt_of_deriv_ne_zero a.ne).hasDerivAt.add
      ((hasDerivAt_pow 2 z).const_mul c)
    norm_num at j
    exact j
  have g := fun z hz => slope (hp z hz).1 (hp z hz).2
  have lo : AntitoneOn (F (1/2)) (Icc x y) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun _ hz => (d _ _ hz).continuousAt.continuousWithinAt)
      (fun _ hz => (d _ _ (interior_subset hz)).differentiableAt.differentiableWithinAt) ?_
    intro z hz
    rw [(d _ z (interior_subset hz)).deriv]
    linarith [(g z (interior_subset hz)).2]
  have hi : MonotoneOn (F 2) (Icc x y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun _ hz => (d _ _ hz).continuousAt.continuousWithinAt)
      (fun _ hz => (d _ _ (interior_subset hz)).differentiableAt.differentiableWithinAt) ?_
    intro z hz
    rw [(d _ z (interior_subset hz)).deriv]
    linarith [(g z (interior_subset hz)).1]
  have u := lo (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  have v := hi (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  unfold F at u v
  constructor <;> linarith
variable {P Q : V}

lemma coords (P Q : V) :
    conv P Q 0 = P 0 * Q 0 + P 1 * Q 2 + P 2 * Q 1 ∧
    conv P Q 1 = P 0 * Q 1 + P 1 * Q 0 + P 2 * Q 2 ∧
    conv P Q 2 = P 0 * Q 2 + P 1 * Q 1 + P 2 * Q 0 := by
  simp only [conv, sum3, sub_zero, sub_self,
    show (0:ZMod 3) - 1 = 2 by decide, show (0:ZMod 3) - 2 = 1 by decide,
    show (1:ZMod 3) - 2 = 2 by decide, show (2:ZMod 3) - 1 = 1 by decide, and_self]

lemma third (h : Prob P) : P 2 = 1 - P 0 - P 1 := by
  have e : ∑ j, P j = 1 := h.2
  rw [sum3] at e
  linarith

lemma law (h : Prob P) (k : Prob Q) : Prob (conv P Q) := by
  refine ⟨fun j => Finset.sum_nonneg fun i _ => mul_nonneg (h.1 i) (k.1 _), ?_⟩
  rw [sum3,(coords P Q).1,(coords P Q).2.1,(coords P Q).2.2,third h,third k]
  ring

lemma upper (h : Prob P) (k : Prob Q) :
    minOutEnt (ZMod 3) (ent P) (ent Q) ≤ ent (conv P Q) := by
  unfold minOutEnt
  refine csInf_le ?_ ⟨P,h,Q,k,rfl,rfl,rfl⟩
  refine ⟨0, ?_⟩
  rintro z ⟨p,hp,q,hq,_,_,rfl⟩
  have u := law hp hq
  exact Finset.sum_nonneg fun j _ => negMulLog_nonneg (u.1 j) (stdSimplex.le_one ⟨_,u⟩ j)

lemma convW (s t a b : ℝ) : conv (wave s a) (wave t b) = wave (s*t) (a+b) := by
  funext i
  have d : ∀ j : ZMod 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  have e := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  rcases d i with rfl|rfl|rfl <;>
    simp only [(coords _ _).1,(coords _ _).2.1,(coords _ _).2.2] <;>
    simp only [wave,Pi.add_apply,unif3,(vals _ _).1,(vals _ _).2.1,(vals _ _).2.2,
      cos_add,sin_add]
  · linear_combination -2/9*s*t*sin a*sin b * e
  · linear_combination 1/9*s*t*sin a*sin b * e
  · linear_combination 1/9*s*t*sin a*sin b * e

lemma pens (a b : ℝ) : pen (a+b) ≤ 2*(pen a+pen b) := by
  unfold pen
  rw [mul_add,cos_add]
  nlinarith [sq_nonneg (sin (3*a)-sin (3*b)), sin_sq_add_cos_sq (3*a),
    sin_sq_add_cos_sq (3*b),sq_nonneg (cos (3*a)+cos (3*b)-2)]

lemma wave0 (s : ℝ) : wave s 0 = symDist s := by
  funext i
  have d : ∀ j : ZMod 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases d i with rfl|rfl|rfl <;>
    simp [wave,unif3,(vals _ _).1,(vals _ _).2.1,(vals _ _).2.2,
      symDist,show (2:ZMod 3) ≠ 0 by decide] <;> ring

lemma rival {s a : ℝ} (hs : 0 < s) (hp : Prob (wave s a))
    (hi : log 3 - ent (wave s a) < 1/100000000) :
    s < 1/1000 ∧ ∃ u : ℝ, s ≤ u ∧ u < 1/1000 ∧ ent (wave s a) = phi3 u ∧
      s^3*pen a ≤ 54*(u^2-s^2) := by
  have w := global_bound hp
  rw [sizeW] at w
  have small : s < 1/1000 := by nlinarith
  have he := angle a hs (by linarith)
  have mn : ent (wave s a) ≤ phi3 s := by
    linarith [he.1,mul_nonneg (pow_nonneg hs.le 3) (pen_nn a)]
  have ge : 0 ≤ ent (wave s a) :=
    Finset.sum_nonneg fun j _ => negMulLog_nonneg (hp.1 j) (stdSimplex.le_one ⟨_,hp⟩ j)
  have e : phi3 1 = 0 := by rw [phi3,evalH]; norm_num [negMulLog_eq_neg]
  obtain ⟨u,hu,eu⟩ := intermediate_value_Icc' (show s ≤ 1 by linarith) cp.continuousOn
    (show ent (wave s a) ∈ Icc (phi3 1) (phi3 s) from ⟨by rwa [e],mn⟩)
  have v := global_bound (symLaw (show u ∈ UnitI from ⟨hs.le.trans hu.1,hu.2⟩))
  rw [← wave0,sizeW,wave0,← show phi3 u = ent (symDist u) from rfl,eu] at v
  have sm : u < 1/1000 := by nlinarith
  refine ⟨small,u,hu.1,sm,eu.symm,?_⟩
  have k := (radial hs hu.1 (by linarith)).2
  linarith [he.1]
lemma polar (x y : ℝ) (hne : x = 0 → y = 0 → False) :
    ∃ a t : ℝ, 0 < a ∧ t ∈ Ico 0 (2 * π) ∧ a * cos t = x ∧ a * sin t = y := by
  let z : ℂ := ⟨x,y⟩
  have hz : z ≠ 0 := fun h => hne (congrArg Complex.re h) (congrArg Complex.im h)
  have hc : ‖z‖ * cos z.arg = x := Complex.norm_mul_cos_arg z
  have hs : ‖z‖ * sin z.arg = y := Complex.norm_mul_sin_arg z
  by_cases h : 0 ≤ z.arg
  · exact ⟨‖z‖, z.arg, norm_pos_iff.mpr hz, ⟨h, by linarith [Complex.arg_le_pi z, pi_pos]⟩,hc,hs⟩
  · refine ⟨‖z‖, z.arg + 2 * π, norm_pos_iff.mpr hz, ⟨by linarith [Complex.neg_pi_lt_arg z, pi_pos], by linarith⟩, ?_, ?_⟩
    · rwa [cos_add_two_pi]
    · rwa [sin_add_two_pi]

lemma uniq {a b t u : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Ico 0 (2 * π))
    (hu : u ∈ Ico 0 (2 * π)) (he : cosPert a t = cosPert b u) : (a,t) = (b,u) := by
  have x := congrFun he 0
  have y := congrFun he 1
  rw [(vals a t).1,(vals b u).1] at x
  rw [(vals a t).2.1,(vals b u).2.1,x] at y
  have w : a * sin t = b * sin u :=
    mul_left_cancel₀ (show √3 / 2 ≠ 0 by positivity) (by linarith)
  have norm : ∀ r v : ℝ, (r*cos v)^2 + (r*sin v)^2 = r^2 := by
    intro r v
    rw [mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one]
  have e := norm a t
  rw [x,w,norm] at e
  have ab : a = b := by nlinarith
  subst b
  have hc := mul_left_cancel₀ ha.ne' x
  have hs := mul_left_cancel₀ ha.ne' w
  have h : cos (t-u) = 1 := by
    rw [cos_sub,hc,hs,← sq,← sq,cos_sq_add_sin_sq]
  have d := (cos_eq_one_iff_of_lt_of_lt (x := t-u)
    (by linarith [ht.1,hu.2]) (by linarith [ht.2,hu.1])).mp h
  rw [sub_eq_zero.mp d]

lemma polar_form (ε : ZMod 3 → ℝ) (hsum : ∑ j, ε j = 0) (hne : ε ≠ 0) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ p.2 ∈ Ico 0 (2 * π) ∧ ε = cosPert p.1 p.2 := by
  rw [sum3] at hsum
  have hs : 0 < √3 := by positivity
  have cases3 : ∀ j : ZMod 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  obtain ⟨a,t,ha,ht,hx,hy⟩ := polar (ε 0) ((ε 2 - ε 1) / √3) (by
    intro hz h
    have e := (div_eq_zero_iff.mp h).resolve_right hs.ne'
    apply hne
    funext j
    rcases cases3 j with rfl|rfl|rfl <;> simp only [Pi.zero_apply] <;> linarith)
  have he : ε = cosPert a t := by
    have hh := (eq_div_iff hs.ne').mp hy
    funext j
    rcases cases3 j with rfl|rfl|rfl
    · rw [(vals a t).1,hx]
    · rw [(vals a t).2.1,hx]; linarith
    · rw [(vals a t).2.2,hx]; linarith
  refine ⟨(a,t), ⟨ha,ht,he⟩, ?_⟩
  rintro ⟨b,u⟩ ⟨hb,hu,hb'⟩
  exact uniq hb ha hu ht (hb'.symm.trans he)

def Phased (P : V) := ∀ A θ : ℝ, 0 < A → P = unif3 + cosPert A θ → ∃ c : ℤ, θ = 2 * π * c / 3


lemma smallTerm {s t u v a : ℝ} (hs : 0 < s) (ht : 0 < t) (ht' : t < 1/1000)
    (hu : s ≤ u) (hv : t ≤ v) (ha : s^3*pen a ≤ 54*(u^2-s^2)) :
    (s*t)^3 * pen a ≤ 54/1000 * ((u*t)^2 - (s*t)^2) := by
  have z := mul_le_mul_of_nonneg_left ht'.le
    (mul_nonneg (mul_nonneg (pow_nonneg hs.le 3) (pen_nn a)) (sq_nonneg t))
  linarith only [z, mul_le_mul_of_nonneg_right ha (sq_nonneg t)]

lemma force {s t a b : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hp : Prob (wave s a)) (hq : Prob (wave t b))
    (hi : log 3 - ent (wave s a) < 1/100000000)
    (hj : log 3 - ent (wave t b) < 1/100000000)
    (hm : ent (conv (wave s a) (wave t b)) =
      minOutEnt (ZMod 3) (ent (wave s a)) (ent (wave t b))) :
    pen a = 0 ∧ pen b = 0 := by
  obtain ⟨ss,u,hu,su,eu,ha⟩ := rival hs hp hi
  obtain ⟨st,v,hv,sv,ev,hb⟩ := rival ht hq hj
  have up := hs.trans_le hu
  have vp := ht.trans_le hv
  have m := upper (symLaw (show u ∈ UnitI from ⟨up.le,by linarith⟩))
    (symLaw (show v ∈ UnitI from ⟨vp.le,by linarith⟩))
  rw [convW,eu,ev] at hm
  have opt : ent (wave (s*t) (a+b)) ≤ phi3 (u*v) := by
    rw [hm]
    rw [← wave0 u,← wave0 v,convW,zero_add,wave0,wave0,wave0] at m
    exact m
  have le := mul_le_mul hu hv ht.le up.le
  have sm : u*v ≤ 1/4 := by nlinarith [mul_le_mul su.le sv.le vp.le (by norm_num)]
  have rd := (radial (mul_pos hs ht) le (by linarith)).1
  have ang := (angle (a+b) (mul_pos hs ht) (le.trans sm)).2
  have p1 := smallTerm hs ht st hu hv ha
  have p2 := smallTerm ht hs ss hv hu hb
  rw [mul_comm t s, mul_comm v s] at p2
  have pp := mul_le_mul_of_nonneg_left (pens a b) (pow_nonneg (mul_pos hs ht).le 3)
  have excess := mul_nonneg
    (sub_nonneg.mpr (pow_le_pow_left₀ hs.le hu 2)) (sub_nonneg.mpr (pow_le_pow_left₀ ht.le hv 2))
  have e : (s*t)^3*(pen a + pen b) ≤ 0 := by
    linarith only [rd,ang,opt,p1,p2,pp,excess]
  have z := nonpos_of_mul_nonpos_right e (show 0 < (s*t)^3 by positivity)
  constructor <;> linarith [pen_nn a, pen_nn b]

lemma reprW {P : V} (hp : Prob P) (hl : ent P < log 3) :
    ∃ s t, 0 < s ∧ P = wave s t := by
  have su : ∑ i, (P - unif3) i = 0 := by
    have hs : ∑ j, P j = 1 := hp.2
    simp only [Pi.sub_apply,unif3,Finset.sum_sub_distrib,hs]
    norm_num [ZMod.card]
  have hn : P - unif3 ≠ 0 := by
    intro h
    have he : unif3 = symDist 0 := by funext i; simp [unif3,symDist]
    rw [sub_eq_zero.mp h,he,unif] at hl
    exact lt_irrefl _ hl
  obtain ⟨⟨a,t⟩,⟨ha,_,e⟩,_⟩ := polar_form _ su hn
  have eq : P = unif3 + cosPert a t := (sub_eq_iff_eq_add.mp e).trans (add_comm _ _)
  change 0 < a at ha
  refine ⟨3*a/2,t,by positivity,?_⟩
  rwa [wave,show 2*(3*a/2)/3=a by ring]

lemma valid {a : ℝ} (h : pen a = 0) : ∃ c : ℤ, a = 2 * π * c / 3 := by
  obtain ⟨c,hc⟩ := (cos_eq_one_iff (3*a)).mp (sub_eq_zero.mp h).symm
  exact ⟨c,by linarith⟩

lemma both {P Q : V} (hp : Prob P) (hq : Prob Q)
    (hi : ent P ∈ Ioo (log 3 - 1/100000000) (log 3))
    (hj : ent Q ∈ Ioo (log 3 - 1/100000000) (log 3))
    (hm : ent (conv P Q) = minOutEnt (ZMod 3) (ent P) (ent Q)) :
    Phased P ∧ Phased Q := by
  constructor
  · intro A a hA h
    obtain ⟨t,b,ht,rfl⟩ := reprW hq hj.2
    have e : P = wave (3*A/2) a := by rwa [wave,show 2*(3*A/2)/3=A by ring]
    rw [e] at hp hi hm
    exact valid (force (by positivity) ht hp hq (by linarith [hi.1]) (by linarith [hj.1]) hm).1
  · intro A a hA h
    obtain ⟨s,b,hs,rfl⟩ := reprW hp hi.2
    have e : Q = wave (3*A/2) a := by rwa [wave,show 2*(3*A/2)/3=A by ring]
    rw [e] at hq hj hm
    exact valid (force hs (by positivity) hp hq (by linarith [hi.1]) (by linarith [hj.1]) hm).2

end Ternary
open Ternary

theorem solution :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ x ∈ Ioo (log 3 - ε₀) (log 3), ∀ y ∈ Ioo (log 3 - ε₀) (log 3),
      ∀ P ∈ stdSimplex ℝ (ZMod 3), ∀ Q ∈ stdSimplex ℝ (ZMod 3),
        ent P = x → ent Q = y → ent (conv P Q) = minOutEnt (ZMod 3) x y →
        (∀ A θ : ℝ, 0 < A → P = unif3 + cosPert A θ → ∃ c : ℤ, θ = 2 * π * c / 3) ∧
        (∀ A θ : ℝ, 0 < A → Q = unif3 + cosPert A θ → ∃ c : ℤ, θ = 2 * π * c / 3) := by
  refine ⟨1/100000000,by norm_num,?_⟩
  intro x hx y hy P hp Q hq ex ey em
  subst x
  subst y
  exact both hp hq hx hy em

end
