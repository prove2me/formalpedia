-- Prove2me | solution 1 for Kyprianou.Ch05.creepingQuadraticGapV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T15:54:58.329176+00:00
-- url     : https://prove2.me/submissions/9b767826-aa47-43ec-a3cf-bfe7340986d7

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false
/-- Split on the order of the two probabilities and multiply the appropriate inequality by a nonnegative factor. -/
theorem solution (a b c : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (hc₁ : c ≤ a * b + 1 - a) (hc₂ : c ≤ a * b + 1 - b) :
    a * (1 - a) ≤ 1 - c := by
  rcases le_total a b with hab | hba
  · have h := mul_le_mul_of_nonneg_right hab (sub_nonneg.mpr ha₁)
    nlinarith
  · have h := mul_le_mul_of_nonneg_left (sub_le_sub_left hba 1) ha₀
    nlinarith

