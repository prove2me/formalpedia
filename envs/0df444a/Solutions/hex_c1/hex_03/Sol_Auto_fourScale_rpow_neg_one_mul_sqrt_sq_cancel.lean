-- Prove2me | solution 1 for Auto.fourScale_rpow_neg_one_mul_sqrt_sq_cancel
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:36:06.537178+00:00
-- url     : https://prove2.me/submissions/33751653-b06b-4d0a-aadf-1d2fd6ed62d0

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(c : ℂ) (g : ℝ)
    (hg : 0 ≤ g) (hzero : g = 0 → c = 0) :
    (c * ((g ^ (-1 : ℝ) : ℝ) : ℂ)) * (Real.sqrt g : ℂ) * (Real.sqrt g : ℂ) = c := by
  rcases eq_or_lt_of_le hg with h0 | h0
  · subst h0; simp [hzero rfl]
  · rw [mul_assoc, mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have : g ^ (-1 : ℝ) * (Real.sqrt g * Real.sqrt g) = 1 := by
      rw [Real.mul_self_sqrt hg, Real.rpow_neg_one]; field_simp
    rw [this]; simp
