-- Prove2me | solution 1 for SubstitutePricing.Dynamic.step_3
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T15:31:13.447975+00:00
-- url     : https://prove2.me/submissions/4140d424-84ac-4cc4-b881-1f84798b456e

import Definitions.hex_5a.hex_c4.Def_SubstitutePricing_Dynamic_Model
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

private theorem log_perspective_concave
    {x y u v a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hu : 0 < u) (hv : 0 < v) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    a * (x * Real.log (u / x)) + b * (y * Real.log (v / y)) ≤
      (a * x + b * y) * Real.log ((a * u + b * v) / (a * x + b * y)) := by
  have hz : 0 < a * x + b * y := by
    simpa only [smul_eq_mul, Set.mem_Ioi] using (convex_Ioi (0 : ℝ)) hx hy ha hb hab
  have hw : a * x / (a * x + b * y) + b * y / (a * x + b * y) = 1 := by
    rw [← add_div, div_self (ne_of_gt hz)]
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2
    (div_pos hu hx) (div_pos hv hy)
    (div_nonneg (mul_nonneg ha hx.le) hz.le)
    (div_nonneg (mul_nonneg hb hy.le) hz.le) hw
  simp only [smul_eq_mul] at hlog
  have harg : a * x / (a * x + b * y) * (u / x) +
      b * y / (a * x + b * y) * (v / y) =
      (a * u + b * v) / (a * x + b * y) := by
    field_simp [ne_of_gt hx, ne_of_gt hy, ne_of_gt hz]
  rw [harg] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hz.le
  convert hmul using 1 <;> first | rfl | field_simp [ne_of_gt hz]

open SubstitutePricing.Dynamic

theorem solution (M : Model) (hM : M.Assumptions)
    (S : Finset (Fin M.n)) (δ : Fin M.n → ℝ) :
    ConcaveOn ℝ (M.positiveProbDomain S) (M.probObjective S δ) := by
  constructor
  · intro x hx y hy a b ha hb hab
    change (∀ i ∈ S, a * x.1 i + b * y.1 i ∈ Set.Ioo (0 : ℝ) 1) ∧
      a * x.2 + b * y.2 ∈ Set.Ioo (0 : ℝ) 1
    constructor
    · intro i hi
      simpa only [smul_eq_mul] using
        (convex_Ioo (0 : ℝ) 1) (hx.1 i hi) (hy.1 i hi) ha hb hab
    · simpa only [smul_eq_mul] using
        (convex_Ioo (0 : ℝ) 1) hx.2 hy.2 ha hb hab
  · intro x hx y hy a b ha hb hab
    change a * (∑ i ∈ S, M.lam * x.1 i *
        (M.a i - M.u0 - M.μ * Real.log (x.1 i) + M.μ * Real.log x.2 - δ i)) +
      b * (∑ i ∈ S, M.lam * y.1 i *
        (M.a i - M.u0 - M.μ * Real.log (y.1 i) + M.μ * Real.log y.2 - δ i)) ≤
      ∑ i ∈ S, M.lam * (a * x.1 i + b * y.1 i) *
        (M.a i - M.u0 - M.μ * Real.log (a * x.1 i + b * y.1 i) +
          M.μ * Real.log (a * x.2 + b * y.2) - δ i)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have hxi := (hx.1 i hi).1
    have hyi := (hy.1 i hi).1
    have hx0 := hx.2.1
    have hy0 := hy.2.1
    have hz : 0 < a * x.1 i + b * y.1 i := by
      simpa only [smul_eq_mul, Set.mem_Ioi] using (convex_Ioi (0 : ℝ)) hxi hyi ha hb hab
    have hw : 0 < a * x.2 + b * y.2 := by
      simpa only [smul_eq_mul, Set.mem_Ioi] using (convex_Ioi (0 : ℝ)) hx0 hy0 ha hb hab
    have hp := log_perspective_concave hxi hyi hx0 hy0 ha hb hab
    rw [Real.log_div (ne_of_gt hx0) (ne_of_gt hxi),
      Real.log_div (ne_of_gt hy0) (ne_of_gt hyi),
      Real.log_div (ne_of_gt hw) (ne_of_gt hz)] at hp
    have hscaled := mul_le_mul_of_nonneg_left hp
      (mul_nonneg hM.lam_pos.le hM.mu_pos.le)
    convert add_le_add_left hscaled
      (M.lam * (M.a i - M.u0 - δ i) * (a * x.1 i + b * y.1 i)) using 1 <;> ring
