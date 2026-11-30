-- Prove2me | Theorems.hex_16.hex_6f.Thm_Kyprianou_Ch05_discountedHitGridThresholdV1
-- name    : Kyprianou.Ch05.discountedHitGridThresholdV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:35:42.322971+00:00
-- url     : https://prove2.me/theorems/166ff0b1-b7bd-4a40-ac4f-22504bb6b36c
-- title:
--   First supermultiplicative grid threshold crossing
-- statement:
--   Select the least positive integer crossing the threshold; the preceding integer is above threshold, so supermultiplicativity provides the lower bound.
-- source:
--   Kyprianou (2006), Exercise 5.9; Bretagnolle (1971); deterministic supporting lemmas.

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch05.discountedHitGridThresholdV1
    (h : ℝ → ℝ) (a r : ℝ) (ha : 0 < a)
    (hstart : a ≤ h r)
    (hmul : ∀ x y, h x * h y ≤ h (x + y))
    (hdecay : ∃ k : ℕ, 0 < k ∧ h ((k : ℝ) * r) < a) :
    ∃ k : ℕ, 2 ≤ k ∧
      (∀ j : ℕ, 0 < j → j < k → a ≤ h ((j : ℝ) * r)) ∧
      a ^ 2 ≤ h ((k : ℝ) * r) ∧ h ((k : ℝ) * r) < a := by sorry
