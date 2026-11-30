-- Prove2me | solution 1 for Kyprianou.Ch05.creepingIncrementBoundV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T15:56:37.185979+00:00
-- url     : https://prove2.me/submissions/cc776821-c9ee-4e78-8731-fbf378f47c07

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false
/-- The Markov sandwich bounds the change by one minus the gap probability. -/
theorem solution (a b c : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hb₁ : b ≤ 1)
    (hl : a * b ≤ c) (hu : c ≤ a * b + 1 - b) :
    |c - a| ≤ 1 - b := by
  apply abs_le.mpr
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha₁) (sub_nonneg.mpr hb₁),
      mul_nonneg ha₀ (sub_nonneg.mpr hb₁)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha₁) (sub_nonneg.mpr hb₁),
      mul_nonneg ha₀ (sub_nonneg.mpr hb₁)]

