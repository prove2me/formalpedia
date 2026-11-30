-- Prove2me | solution 2 for Auto.aux_reduction_min_scale_third_le
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:52:45.776129+00:00
-- url     : https://prove2.me/submissions/77a5a882-d30c-4bff-bc6f-8345488e6c28

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution{t lam : ℝ} {h : ℕ}
    (ht : 0 < t) (hlam : 0 < lam)
    (hscale : t / lam ≤ Real.rpow 2 (-(h : ℝ))) (p : ℝ) :
    min 1 (lam⁻¹ * |p|) ≤ Real.rpow 2 (-((h : ℝ) / 3)) *
      Real.rpow (1 + t⁻¹ * |p|) (1 / 3 : ℝ) := by
  show min 1 (lam⁻¹ * |p|) ≤ (2 : ℝ) ^ (-((h : ℝ) / 3)) * (1 + t⁻¹ * |p|) ^ (1 / 3 : ℝ)
  set a : ℝ := (2 : ℝ) ^ (-(h : ℝ)) with ha
  set y : ℝ := t⁻¹ * |p| with hy
  have hy0 : 0 ≤ y := by positivity
  have ha0 : 0 ≤ a := by positivity
  have hle : lam⁻¹ * |p| ≤ a * y := by
    have e : lam⁻¹ * |p| = (t / lam) * y := by rw [hy]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right hscale hy0
  have hmin : min 1 (a * y) ≤ (a * y) ^ (1 / 3 : ℝ) := by
    have hx : 0 ≤ a * y := by positivity
    rcases le_total (a * y) 1 with h' | h'
    · rw [min_eq_right h']
      rcases eq_or_lt_of_le hx with h0 | h0
      · rw [← h0]; simp
      · calc a * y = (a * y) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (a * y) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_ge h0 h' (by norm_num)
    · rw [min_eq_left h']; exact Real.one_le_rpow h' (by norm_num)
  calc min 1 (lam⁻¹ * |p|) ≤ min 1 (a * y) := min_le_min le_rfl hle
    _ ≤ (a * y) ^ (1 / 3 : ℝ) := hmin
    _ = a ^ (1 / 3 : ℝ) * y ^ (1 / 3 : ℝ) := Real.mul_rpow ha0 hy0
    _ ≤ a ^ (1 / 3 : ℝ) * (1 + y) ^ (1 / 3 : ℝ) := by
        gcongr
        linarith
    _ = (2 : ℝ) ^ (-((h : ℝ) / 3)) * (1 + t⁻¹ * |p|) ^ (1 / 3 : ℝ) := by
        rw [ha, ← Real.rpow_mul (by norm_num)]; congr 2; ring
