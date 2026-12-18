-- Prove2me | solution 1 for RoulletRioul2026.mgl_fails_Z3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T02:32:34.235779+00:00
-- url     : https://prove2.me/submissions/40580c66-686e-48e7-b675-e0e4f7b28bba

import Definitions.hex_35.hex_c9.Def_RoulletRioul2026_Defs
import Mathlib

open Real Set RoulletRioul2026
noncomputable section
namespace Ternary

lemma sum3 (f : ZMod 3 → ℝ) : ∑ j, f j = f 0 + f 1 + f 2 := by
  have e : (Finset.univ : Finset (ZMod 3)) = {0,1,2} := by decide
  rw [e]
  simp [show (1 : ZMod 3) ≠ 2 by decide, show (0 : ZMod 3) ≠ 2 by decide, add_assoc]

def poly (x : ℝ) := (1/3+x)*log 3 - x - 3/2*x^2 + 3/2*x^3

lemma remainder (x : ℝ) (hx : |x| ≤ 1/6) :
    |negMulLog (1/3+x) - poly x| ≤ 171 * x^4 := by
  have h : |-(3*x)| ≤ 1/2 := by rw [abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]; linarith
  let z := -(3*x)
  let e := z + z^2/2 + z^3/3 + log (1-z)
  have he : |e| ≤ 162*x^4 := by
    have a := abs_log_sub_add_sum_range_le (x := z) (by unfold z; linarith) 3
    norm_num [Finset.sum_range_succ] at a
    refine a.trans ?_
    apply (div_le_iff₀ (by unfold z; linarith : 0 < 1 - |z|)).mpr
    calc
      |z|^4 = 81*x^4 := by rw [Even.pow_abs (by decide : Even 4)]; unfold z; ring
      _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ 1/2 - |z| by unfold z; linarith) (show 0 ≤ x^4 by positivity)]
  have ha := abs_le.mp hx
  have hb : |1/3+x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have eq : negMulLog (1/3+x) - poly x = -(1/3+x)*e - 9*x^4 := by
    have hl : log (1/3+x) = log (1-z) - log 3 := by
      rw [← log_div (by unfold z; linarith : 1-z ≠ 0) (by norm_num)]
      congr 1
      unfold z
      ring
    rw [negMulLog_eq_neg]
    simp only [hl,poly,e]
    unfold z
    ring
  rw [eq]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 9 * x^4)]
  nlinarith [mul_le_mul hb he (abs_nonneg _) zero_le_one]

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

lemma fine (p : ℝ) (hp : (p - 1/3)^2 ≤ 1/1000000) :
    1.49 * (p-1/3)^2 ≤ gap p ∧ gap p ≤ 1.51 * (p-1/3)^2 := by
  let x := p - 1/3
  change x^2 ≤ 1/1000000 at hp
  have hx : |x| ≤ 1/1000 := by rw [abs_le]; constructor <;> nlinarith
  have h := abs_le.mp (remainder x (by linarith))
  have eq : 1/3+x = p := by unfold x; ring
  unfold poly at h
  rw [eq] at h
  have c := mul_le_mul_of_nonneg_right (abs_le.mp hx).1 (sq_nonneg x)
  have d := mul_le_mul_of_nonneg_right (abs_le.mp hx).2 (sq_nonneg x)
  have v := mul_le_mul_of_nonneg_right hp (sq_nonneg x)
  change 1.49 * x^2 ≤ p*log 3 - x - negMulLog p ∧ p*log 3 - x - negMulLog p ≤ 1.51*x^2
  constructor <;> linarith [sq_nonneg x]

lemma sumgap {P : V} (h : Prob P) : ∑ j, gap (P j) = log 3 - ent P := by
  have hs : ∑ j, P j = 1 := h.2
  simp only [gap,Finset.sum_sub_distrib, ← Finset.sum_mul, hs, ent]
  norm_num [ZMod.card]

lemma global_bound {P : V} (h : Prob P) : dist2 P ≤ 4 * (log 3 - ent P) := by
  rw [← sumgap h, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by
    unfold gap
    linarith [coarse (P j) (h.1 j) (stdSimplex.le_one ⟨P,h⟩ j)]

lemma local_bound {P : V} (h : Prob P) (hs : dist2 P ≤ 1/1000000) :
    1.49 * dist2 P ≤ log 3 - ent P ∧ log 3 - ent P ≤ 1.51 * dist2 P := by
  rw [← sumgap h,dist2,Finset.mul_sum,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun j _ => (fine _ ((component P j).trans hs)).1,
    Finset.sum_le_sum fun j _ => (fine _ ((component P j).trans hs)).2⟩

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

lemma comm (P Q : V) : conv P Q = conv Q P := by
  funext i
  have d : ∀ j : ZMod 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases d i with rfl|rfl|rfl
  · rw [(coords P Q).1,(coords Q P).1]; ring
  · rw [(coords P Q).2.1,(coords Q P).2.1]; ring
  · rw [(coords P Q).2.2,(coords Q P).2.2]; ring

lemma prod (h : Prob P) (k : Prob Q) :
    dist2 (conv P Q) = 3/2 * dist2 P * dist2 Q := by
  simp only [dist2,sum3,(coords P Q).1,(coords P Q).2.1,(coords P Q).2.2,third h,third k]
  ring

lemma near (h : Prob P) (k : Prob Q) {d : ℝ} (hd : d ≤ 1/10000000)
    (hx : log 3 - ent P = d) (hy : log 3 - ent Q = d) :
    log 3 - ent (conv P Q) ≤ 1.03 * d^2 := by
  have u : dist2 P ≤ 1/1000000 := by linarith [global_bound h]
  have v : dist2 Q ≤ 1/1000000 := by linarith [global_bound k]
  have w : dist2 (conv P Q) ≤ 1/1000000 := by
    rw [prod h k]
    linarith [mul_le_mul u v (nn _) (by norm_num)]
  have a := (local_bound h u).1
  have b := (local_bound k v).1
  rw [hx] at a
  rw [hy] at b
  have c := (local_bound (law h k) w).2
  rw [prod h k] at c
  linarith [mul_le_mul a b (mul_nonneg (by norm_num) (nn _))
    (le_trans (mul_nonneg (by norm_num) (nn _)) a),sq_nonneg d]

abbrev m := minOutEnt (ZMod 3)

lemma mcomm (x y : ℝ) : m x y = m y x := by
  unfold m minOutEnt
  congr 1
  ext z
  constructor
  · rintro ⟨p,h,q,k,a,b,c⟩
    exact ⟨q,k,p,h,b,a,(congrArg ent (comm q p)).trans c⟩
  · rintro ⟨p,h,q,k,a,b,c⟩
    exact ⟨q,k,p,h,b,a,(congrArg ent (comm q p)).trans c⟩

lemma upper (h : Prob P) (k : Prob Q) :
    m (ent P) (ent Q) ≤ ent (conv P Q) := by
  unfold m minOutEnt
  refine csInf_le ?_ ⟨P,h,Q,k,rfl,rfl,rfl⟩
  refine ⟨0, ?_⟩
  rintro z ⟨p,hp,q,hq,_,_,rfl⟩
  have u := law hp hq
  exact Finset.sum_nonneg fun j _ => negMulLog_nonneg (u.1 j) (stdSimplex.le_one ⟨_,u⟩ j)

lemma lower {x : ℝ} (hx : ∃ p, Prob p ∧ ent p = x)
    (hs : log 3 - x ≤ 1/10000000) :
    log 3 - 1.03 * (log 3 - x)^2 ≤ m x x := by
  obtain ⟨p,hp,he⟩ := hx
  apply le_csInf
  · exact ⟨ent (conv p p),p,hp,p,hp,he,he,rfl⟩
  · rintro z ⟨u,hu,v,hv,a,b,rfl⟩
    linarith [near hu hv hs (by rw [a]) (by rw [b])]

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

lemma edge {x : ℝ} (hx : x ∈ Icc 0 (log 3)) : m (log 3) x ≤ log 3 := by
  obtain ⟨p,hp,rfl⟩ := attain hx
  have h := symLaw (show (0:ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
  have u := upper h hp
  rw [unif] at u
  exact u.trans (by linarith [global_bound (law h hp), nn (conv (symDist 0) p)])

lemma witness :
    m (log 3 - log 2 / 3) (log 3 - log 2 / 3) ≤ log 3 - 1/18 := by
  have h := symLaw (show (1/2:ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
  have a := upper h h
  have e : ent (symDist (1/2)) = log 3 - log 2 / 3 := by
    rw [evalH]
    rw [show ((1:ℝ)+2*(1/2))/3 = 2/3 by norm_num, show ((1:ℝ)-1/2)/3 = (2*3)⁻¹ by norm_num]
    simp only [negMulLog_eq_neg,log_inv,log_div (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (3:ℝ) ≠ 0),
      log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (3:ℝ) ≠ 0)]
    ring
  rw [e] at a
  apply a.trans
  have w : conv (symDist (1/2)) (symDist (1/2)) = symDist (1/4) := by
    funext i
    have d : ∀ j : ZMod 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    rcases d i with rfl|rfl|rfl <;>
      simp only [(coords _ _).1,(coords _ _).2.1,(coords _ _).2.2] <;>
      norm_num [symDist,show (2:ZMod 3) ≠ 0 by decide]
  have l := log_le_sub_one_of_pos (show 0 < (2:ℝ)^3 / 3^2 by norm_num)
  rw [log_div (by norm_num) (by norm_num), log_pow,log_pow] at l
  rw [w,evalH,negMulLog_eq_neg]
  rw [show ((1:ℝ)+2*(1/4))/3 = 2⁻¹ by norm_num,
      show ((1:ℝ)-1/4)/3 = (2^2)⁻¹ by norm_num]
  simp only [log_inv,log_pow]
  norm_num at *
  linarith

lemma interpolate (h : MGLHolds (ZMod 3)) {x y : ℝ}
    (hx : x ∈ Icc 0 (log 3)) (hy : y ∈ Icc 0 (log 3)) :
    m (log 3 - (log 3 - x)/100000000) y ≤
      log 3 - (log 3 - m x y)/100000000 := by
  unfold MGLHolds at h
  norm_num [ZMod.card] at h
  have a : ConvexOn ℝ (Icc 0 (log 3)) (fun u => m u y) := h y hy.1 hy.2
  have b := a.2 hx (show log 3 ∈ Icc 0 (log 3) from ⟨log_nonneg (by norm_num),le_rfl⟩)
    (show (0:ℝ) ≤ 1/100000000 by norm_num)
    (show (0:ℝ) ≤ 99999999/100000000 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at b
  rw [show (1/100000000:ℝ)*x + 99999999/100000000*log 3 =
    log 3 - (log 3 - x)/100000000 by ring] at b
  linarith [edge hy]

end Ternary
open Ternary

theorem solution : ¬ MGLHolds (ZMod 3) := by
  intro h
  let x := log 3 - log 2 / 3
  let y := log 3 - (log 3 - x)/100000000
  have h2 := log_two_lt_d9
  have h1 := log_two_gt_d9
  have h3 := log_le_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≤ 3)
  have hx : x ∈ Icc 0 (log 3) := by unfold x; constructor <;> linarith
  have hy : y ∈ Icc 0 (log 3) := by unfold y x; constructor <;> linarith
  have u : m y x ≤ log 3 - (log 3 - m x x)/100000000 := interpolate h hx hx
  have v : m y y ≤ log 3 - (log 3 - m x y)/100000000 := interpolate h hx hy
  rw [mcomm x y] at v
  have b : m x x ≤ log 3 - 1/18 := witness
  have w := lower (attain hy) (by unfold y x; linarith)
  have r : log 3 - y ≤ (0.694/3)/100000000 := by unfold y x; linarith
  have s := pow_le_pow_left₀ (sub_nonneg.mpr hy.2) r 2
  linarith only [s,u,v,b,w]

end
