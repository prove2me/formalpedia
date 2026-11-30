-- Prove2me | solution 1 for Kyprianou.Ch05.exponentialSublevelMeanBoundV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:27:24.679649+00:00
-- url     : https://prove2.me/submissions/cfd8a590-a089-405d-a207-44a94e958eda

import Mathlib
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false
theorem solution
    (A : ℝ → ℝ) (hA : ∀ u, 0 ≤ A u)
    (t : ℝ) (ht : 0 ≤ t) (K U : ℝ) (hU : 0 < U) :
    (∫⁻ u in Icc (0 : ℝ) U, ENNReal.ofReal (Real.exp (-2 * t * A u)) ∂volume) *
        (ENNReal.ofReal U)⁻¹ ≤
      ENNReal.ofReal (Real.exp (-2 * t * K)) +
        (∫⁻ u in Icc (0 : ℝ) U, ENNReal.ofReal (if A u ≤ K then 1 else 0) ∂volume) *
          (ENNReal.ofReal U)⁻¹ := by
  classical
  let c := ENNReal.ofReal (Real.exp (-2 * t * K))
  let B (u : ℝ) := ENNReal.ofReal (if A u ≤ K then (1 : ℝ) else 0)
  have hpt (u : ℝ) : ENNReal.ofReal (Real.exp (-2 * t * A u)) ≤ c + B u := by
    by_cases h : A u ≤ K
    · have he : Real.exp (-2 * t * A u) ≤ 1 := by
        exact (Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg
          (by linarith : -2 * t ≤ 0) (hA u))).trans_eq Real.exp_zero
      exact (ENNReal.ofReal_le_ofReal he).trans (by simp [B, h])
    · have he : -2 * t * A u ≤ -2 * t * K :=
        mul_le_mul_of_nonpos_left (le_of_lt (lt_of_not_ge h)) (by linarith)
      simpa [B, h, c] using ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr he)
  calc
    _ ≤ (∫⁻ u in Icc (0 : ℝ) U, (c + B u) ∂volume) *
          (ENNReal.ofReal U)⁻¹ := mul_le_mul_left (lintegral_mono hpt) _
    _ = (c * ENNReal.ofReal U + ∫⁻ u in Icc (0 : ℝ) U, B u ∂volume) *
          (ENNReal.ofReal U)⁻¹ := by
        rw [lintegral_add_left measurable_const, lintegral_const,
          Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
    _ = c + (∫⁻ u in Icc (0 : ℝ) U, B u ∂volume) * (ENNReal.ofReal U)⁻¹ := by
        rw [add_mul, ENNReal.mul_inv_cancel_right
          (ne_of_gt (ENNReal.ofReal_pos.mpr hU)) ENNReal.ofReal_ne_top]
    _ = _ := rfl

