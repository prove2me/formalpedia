-- Prove2me | solution 1 for MatMulTimeLP.lemma_5_6
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:45:48.748627+00:00
-- url     : https://prove2.me/submissions/abe8eb0e-c263-4de0-9e2c-1d2e578553e0

import Mathlib
import Definitions.hex_e6.hex_7b.Def_MatMulTimeLP_FixPoint

section
open scoped Matrix.Norms.L2Operator

namespace MatMulTimeLP.Dev.L56

open Matrix MatMulTimeLP

theorem mulVec_dot_le {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (hH : ‖H‖ ≤ 1) (u : Fin n → ℝ) :
    (H *ᵥ u) ⬝ᵥ (H *ᵥ u) ≤ u ⬝ᵥ u := by
  have h := Matrix.l2_opNorm_mulVec H (WithLp.toLp 2 u)
  have e : ∀ v : Fin n → ℝ, ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v‖ ^ 2 = v ⬝ᵥ v := by
    intro v
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => by positivity))]
    simp [dotProduct, sq]
  have h2 : ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (H *ᵥ u)‖ ≤ ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n))‖ := by
    refine h.trans ?_
    exact mul_le_of_le_one_left (norm_nonneg _) hH
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have e2 := e (H *ᵥ u)
  have e3 : ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n))‖ ^ 2 = u ⬝ᵥ u := e u
  rw [e2, e3] at h3
  exact h3


theorem dpsi_xi_ge {x : ℝ} (hx : 1 ≤ x) : dpsi (x - 1 / x) = (x ^ 2 - 1) / (2 * (x ^ 2 + 2 * x - 1)) := by
  have hx0 : 0 < x := by linarith
  have h1 : 0 ≤ x - 1 / x := by
    rw [sub_nonneg, div_le_iff₀ hx0]; nlinarith
  unfold dpsi
  rw [abs_of_nonneg h1]
  have : 0 < x ^ 2 + 2 * x - 1 := by nlinarith
  field_simp
  ring

theorem dpsi_xi_le {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1) :
    dpsi (x - 1 / x) = (x ^ 2 - 1) / (2 * (1 + 2 * x - x ^ 2)) := by
  have h1 : x - 1 / x ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hx0]; nlinarith
  unfold dpsi
  rw [abs_of_nonpos h1]
  have : 0 < 1 + 2 * x - x ^ 2 := by nlinarith
  field_simp
  ring

theorem aux_mixed (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (ht1 : t < 1) :
   2*((( (1+s)^2 - 1) * (1 + 2*(1-t) - (1-t)^2) - ((1+s)^2+2*(1+s)-1) * ((1-t)^2-1)) * ((1+s)*(1-t)+1)) ≤ ((1+s)-(1-t)) * (2 * ((1+s)^2+2*(1+s)-1) * (2*(1+2*(1-t)-(1-t)^2))) := by
  have h1 : 0 < 1 - t := by linarith
  nlinarith [mul_nonneg hs ht, mul_nonneg (mul_nonneg hs ht) hs, mul_nonneg (mul_nonneg hs ht) ht, mul_nonneg (mul_nonneg hs hs) ht, mul_nonneg (mul_nonneg hs ht) h1.le, mul_nonneg hs h1.le, mul_nonneg ht h1.le, mul_nonneg (mul_nonneg hs hs) h1.le, mul_nonneg (mul_nonneg ht ht) h1.le, mul_nonneg (mul_nonneg hs ht) (mul_nonneg hs h1.le), mul_nonneg (mul_nonneg hs ht) (mul_nonneg ht h1.le), mul_nonneg (mul_nonneg hs ht) (mul_nonneg hs ht)]

theorem key_xy {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : y ≤ x) :
    (dpsi (x - 1 / x) - dpsi (y - 1 / y)) * (x * y + 1) ≤ x - y := by
  rcases le_total 1 x with h1 | h1 <;> rcases le_total 1 y with h2 | h2
  · rw [dpsi_xi_ge h1, dpsi_xi_ge h2]
    have p1 : 0 < x ^ 2 + 2 * x - 1 := by nlinarith
    have p2 : 0 < y ^ 2 + 2 * y - 1 := by nlinarith
    rw [div_sub_div _ _ (by positivity) (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 h1), mul_pos hx hy, mul_nonneg (mul_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 h2)) (sub_nonneg.2 h1)]
  · rw [dpsi_xi_ge h1, dpsi_xi_le hy h2]
    have p1 : 0 < x ^ 2 + 2 * x - 1 := by nlinarith
    have p2 : 0 < 1 + 2 * y - y ^ 2 := by nlinarith
    rw [div_sub_div _ _ (by positivity) (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have := aux_mixed (x - 1) (1 - y) (by linarith) (by linarith) (by linarith)
    ring_nf at this ⊢
    linarith
  · have : x = 1 ∧ y = 1 := by constructor <;> linarith
    obtain ⟨rfl, rfl⟩ := this
    norm_num [dpsi]
  · rw [dpsi_xi_le hx h1, dpsi_xi_le hy h2]
    have p1 : 0 < 1 + 2 * x - x ^ 2 := by nlinarith
    have p2 : 0 < 1 + 2 * y - y ^ 2 := by nlinarith
    rw [div_sub_div _ _ (by positivity) (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 h1), mul_pos hx hy, mul_nonneg (mul_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 h2)) (sub_nonneg.2 h1)]
theorem coord_xy {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : y ≤ x) :
    4 * (dpsi (x - 1 / x) - dpsi (y - 1 / y)) * ((x - 1 / x) - (y - 1 / y)) ≤
      ((x - 1 / x) - (y - 1 / y)) ^ 2 - ((x + 1 / x - 2) - (y + 1 / y - 2)) ^ 2 := by
  have k := key_xy hx hy hxy
  set D := dpsi (x - 1 / x) - dpsi (y - 1 / y) with hD
  have hw : 0 < x * y := mul_pos hx hy
  have e1 : (x - 1 / x) - (y - 1 / y) = (x - y) * (x * y + 1) / (x * y) := by
    field_simp; ring
  have e2 : ((x - 1 / x) - (y - 1 / y)) ^ 2 - ((x + 1 / x - 2) - (y + 1 / y - 2)) ^ 2
      = 4 * (x - y) ^ 2 / (x * y) := by
    field_simp; ring
  rw [e2, e1, ← sub_nonneg]
  have e3 : 4 * (x - y) ^ 2 / (x * y) - 4 * D * ((x - y) * (x * y + 1) / (x * y))
      = 4 * (x - y) * ((x - y) - D * (x * y + 1)) / (x * y) := by
    field_simp
  rw [e3]
  exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hw.le

theorem xi_facts (a : ℝ) : ∃ x : ℝ, 0 < x ∧ a = x - 1 / x ∧ f a = x + 1 / x - 2 := by
  have pa : 0 < a ^ 2 + 4 := by positivity
  have p2 : Real.sqrt (a ^ 2 + 4) ^ 2 = a ^ 2 + 4 := Real.sq_sqrt pa.le
  have p0 : 0 ≤ Real.sqrt (a ^ 2 + 4) := Real.sqrt_nonneg _
  set p := Real.sqrt (a ^ 2 + 4) with hp
  have hx : 0 < (p + a) / 2 := by
    by_contra hc
    nlinarith
  have hinv : 1 / ((p + a) / 2) = (p - a) / 2 := by
    rw [div_eq_div_iff (ne_of_gt hx) two_ne_zero]
    nlinarith
  refine ⟨(p + a) / 2, hx, ?_, ?_⟩
  · rw [hinv]; ring
  · rw [hinv]; unfold f; ring

theorem coord_le {a b : ℝ} (hab : b ≤ a) :
    4 * (dpsi a - dpsi b) * (a - b) ≤ (a - b) ^ 2 - (f a - f b) ^ 2 := by
  obtain ⟨x, hx, ha, hfa⟩ := xi_facts a
  obtain ⟨y, hy, hb, hfb⟩ := xi_facts b
  have hxy : y ≤ x := by
    by_contra hc
    rw [not_le] at hc
    have : 1 / y < 1 / x := one_div_lt_one_div_of_lt hx hc
    linarith
  rw [hfa, hfb, ha, hb]
  exact coord_xy hx hy hxy


theorem coord_all (a b : ℝ) :
    4 * (dpsi a - dpsi b) * (a - b) ≤ (a - b) ^ 2 - (f a - f b) ^ 2 := by
  rcases le_total b a with h | h
  · exact coord_le h
  · have := coord_le h
    nlinarith [this]

theorem dpsi_neg (t : ℝ) : dpsi (-t) = - dpsi t := by
  unfold dpsi; rw [abs_neg]; ring

theorem psi_neg (t : ℝ) : psi (-t) = psi t := by
  unfold psi; rw [abs_neg]

theorem psi_nonneg (t : ℝ) : 0 ≤ psi t := by
  unfold psi
  have h0 := abs_nonneg t
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + |t| / 2 by positivity)
  linarith

theorem psi_tangent_pos {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    psi a + dpsi a * (b - a) ≤ psi b := by
  have h2a : 0 < 2 + a := by linarith
  have hda : dpsi a = a / (2 * (2 + a)) := by unfold dpsi; rw [abs_of_nonneg ha]
  have hpa : psi a = a / 2 - Real.log (1 + a / 2) := by unfold psi; rw [abs_of_nonneg ha]
  rcases le_total 0 b with hb | hb
  · have h2b : 0 < 2 + b := by linarith
    have hpb : psi b = b / 2 - Real.log (1 + b / 2) := by unfold psi; rw [abs_of_nonneg hb]
    have hl : Real.log ((2 + b) / (2 + a)) ≤ (2 + b) / (2 + a) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have e1 : Real.log (1 + b / 2) - Real.log (1 + a / 2) = Real.log ((2 + b) / (2 + a)) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1; field_simp
    have e2 : (2 + b) / (2 + a) - 1 = (b - a) / (2 + a) := by field_simp; ring
    have e3 : a / (2 * (2 + a)) * (b - a) = (b - a) / 2 - (b - a) / (2 + a) := by
      field_simp; ring
    rw [hda, hpa, hpb, e3]
    linarith
  · -- b ≤ 0
    have hpb : psi b = psi (-b) := (psi_neg b).symm
    have h0 := psi_nonneg (-b)
    -- tangent at a evaluated at 0
    have hl : Real.log (2 / (2 + a)) ≤ 2 / (2 + a) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have e1 : Real.log (1 + 0 / 2) - Real.log (1 + a / 2) = Real.log (2 / (2 + a)) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1; field_simp; ring
    have e2 : 2 / (2 + a) - 1 = (0 - a) / (2 + a) := by field_simp; ring
    have e3 : a / (2 * (2 + a)) * (0 - a) = (0 - a) / 2 - (0 - a) / (2 + a) := by
      field_simp; ring
    have hda0 : 0 ≤ dpsi a := by rw [hda]; positivity
    have : psi a + dpsi a * (0 - a) ≤ 0 := by
      rw [hda, hpa, e3]; simp at e1; linarith
    nlinarith [mul_nonneg hda0 (neg_nonneg.2 hb)]

theorem psi_tangent (a b : ℝ) : psi a + dpsi a * (b - a) ≤ psi b := by
  rcases le_total 0 a with ha | ha
  · exact psi_tangent_pos ha b
  · have := psi_tangent_pos (neg_nonneg.2 ha) (-b)
    rw [psi_neg, dpsi_neg, psi_neg] at this
    nlinarith [this]


theorem breg_sum {n : ℕ} (z y : Fin n → ℝ) :
    bregPsi z y + bregPsi y z = ∑ i, (dpsi (z i) - dpsi (y i)) * (z i - y i) := by
  unfold bregPsi bregmanSep
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

theorem breg_nonneg {n : ℕ} (z y : Fin n → ℝ) : 0 ≤ bregPsi z y := by
  unfold bregPsi bregmanSep
  refine Finset.sum_nonneg (fun i _ => ?_)
  have := psi_tangent (y i) (z i)
  linarith

theorem main_ineq {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) (hH : ‖H‖ ≤ 1)
    (z y : Fin n → ℝ) :
    2 * (bregPsi z y + bregPsi y z) +
          1 / 2 * ((fixF H h z - fixF H h y) ⬝ᵥ (fixF H h z - fixF H h y)) ≤
        (fixF H h z - fixF H h y) ⬝ᵥ (z - y) := by
  set u : Fin n → ℝ := fv z - fv y with hu
  set v : Fin n → ℝ := H *ᵥ u with hv
  have hF : fixF H h z - fixF H h y = (z - y) - v := by
    rw [hv, hu, Matrix.mulVec_sub]
    unfold fixF
    ext i
    simp
    ring
  have hvle := mulVec_dot_le H hH u
  rw [← hv] at hvle
  have e1 : ((z - y) - v) ⬝ᵥ ((z - y) - v) = (z - y) ⬝ᵥ (z - y) - 2 * (v ⬝ᵥ (z - y)) + v ⬝ᵥ v := by
    generalize z - y = w
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm v w]
    ring
  have e2 : ((z - y) - v) ⬝ᵥ (z - y) = (z - y) ⬝ᵥ (z - y) - v ⬝ᵥ (z - y) := by
    simp only [sub_dotProduct]
  have hsum : 2 * (bregPsi z y + bregPsi y z) ≤ 1 / 2 * ((z - y) ⬝ᵥ (z - y) - u ⬝ᵥ u) := by
    rw [breg_sum]
    simp only [dotProduct, Pi.sub_apply, hu]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have := coord_all (z i) (y i)
    simp only [fv]
    nlinarith [this]
  rw [hF, e1, e2]
  nlinarith [hsum, hvle]

end MatMulTimeLP.Dev.L56

namespace MatMulTimeLP

open Matrix

theorem chk_lemma_5_6 {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) (hH : ‖H‖ ≤ 1) :
    (∀ z y : Fin n → ℝ,
      2 * (bregPsi z y + bregPsi y z) +
          1 / 2 * ((fixF H h z - fixF H h y) ⬝ᵥ (fixF H h z - fixF H h y)) ≤
        (fixF H h z - fixF H h y) ⬝ᵥ (z - y)) ∧
    IsCoCoercive (fixF H h) (1 / 2) ∧ IsRelStronglyMonotone (fixF H h) bregPsi 2 := by
  have main := fun z y => Dev.L56.main_ineq H h hH z y
  refine ⟨main, ?_, ?_⟩
  · intro x y
    have h1 := main x y
    have h2 := Dev.L56.breg_nonneg x y
    have h3 := Dev.L56.breg_nonneg y x
    linarith
  · intro x y
    have h1 := main x y
    have h3 := Dev.L56.breg_nonneg y x
    have h4 : 0 ≤ (fixF H h x - fixF H h y) ⬝ᵥ (fixF H h x - fixF H h y) :=
      Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
    linarith

end MatMulTimeLP

end

theorem solution : type_of% @MatMulTimeLP.chk_lemma_5_6 := @MatMulTimeLP.chk_lemma_5_6
