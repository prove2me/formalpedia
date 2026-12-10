-- Prove2me | solution 1 for Mata2024.Bridges.payoffClipGlobalLipschitz
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:59:31.867459+00:00
-- url     : https://prove2.me/submissions/9fbf353a-6e74-4143-b85a-bd9282de3baf

import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem solution (w : ℝ→ℝ) (C : ℝ) (hC : 0≤C)
    (hB : ∀ x ≥ 0, ∀ y ≥ x, 0≤w y-w x ∧ w y-w x≤C*(y-x)) :
    ∀ x y, |w (max 0 x)-w (max 0 y)|≤C*|x-y| := by
  intro x y
  have H (x y : ℝ) (hxy : x≤y) : |w (max 0 x)-w (max 0 y)|≤C*|x-y| := by
    have H := hB (max 0 x) (le_max_left _ _) (max 0 y) (max_le_max_left _ hxy)
    rw [abs_of_nonpos (sub_nonpos_of_le (sub_nonneg.mp H.1)),abs_of_nonpos (sub_nonpos.mpr hxy)]
    have he : max 0 y-max 0 x≤y-x := by
      by_cases h : 0≤y
      · rw [max_eq_right h]
        exact sub_le_sub_left (le_max_right _ _) _
      · rw [max_eq_left (le_of_not_ge h),max_eq_left (hxy.trans (le_of_not_ge h)),sub_self]
        exact sub_nonneg.mpr hxy
    linarith [H.2,mul_le_mul_of_nonneg_left he hC]
  rcases le_total x y with h|h
  · exact H x y h
  · simpa only [abs_sub_comm] using H y x h
