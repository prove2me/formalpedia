-- Prove2me | Theorems.hex_04.hex_9d.Thm_Kyprianou_Ch05_WorkerF_extendedExponentFromTail
-- name    : Kyprianou.Ch05.WorkerF.extendedExponentFromTail
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:27:41.998947+00:00
-- url     : https://prove2.me/theorems/049d5828-5ea2-4faa-9e80-5590c61bfcae
-- title:
--   extendedExponentFromTail
-- statement:
--   Remove the positive exponential prefactor and take the limit.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Mathlib
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.extendedExponentFromTail
    (a η c : ℝ) (J : ℝ → ℝ) (hη : 0 < η)
    (hJ : Tendsto J atTop (nhds 0))
    (hpos : ∀ᶠ u in atTop, 0 ≤ Real.exp (-a*u)/η*(c+J u)) : 0 ≤ c  := by
  sorry
