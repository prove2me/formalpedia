-- Prove2me | solution 1 for Auto.aux_reduction_min_le_rpow_one_third
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:35:57.761126+00:00
-- url     : https://prove2.me/submissions/4c12b85b-52a8-43e5-87ba-7fbc65cc2739

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution{x : ℝ} (hx : 0 ≤ x) :
    min 1 x ≤ Real.rpow x (1 / 3 : ℝ) := by
  show min 1 x ≤ x ^ (1 / 3 : ℝ)
  rcases le_total x 1 with h | h
  · rw [min_eq_right h]
    rcases eq_or_lt_of_le hx with h0 | h0
    · subst h0; simp
    · calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
        _ ≤ x ^ (1 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_ge h0 h (by norm_num)
  · rw [min_eq_left h]
    exact Real.one_le_rpow h (by norm_num)
