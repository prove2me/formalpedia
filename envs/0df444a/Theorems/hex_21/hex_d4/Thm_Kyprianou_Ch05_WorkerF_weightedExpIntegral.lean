-- Prove2me | Theorems.hex_21.hex_d4.Thm_Kyprianou_Ch05_WorkerF_weightedExpIntegral
-- name    : Kyprianou.Ch05.WorkerF.weightedExpIntegral
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:01:44.228897+00:00
-- url     : https://prove2.me/theorems/21d4df37-ce2f-5823-b075-d4fc2a1ac130
-- title:
--   weightedExpIntegral
-- statement:
--   Combine exponentials and integrate the exponential kernel on the positive halfline.
-- source:
--   Kyprianou (2006), Exercise 5.8, analytic helper

import Mathlib
open MeasureTheory Filter Set
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.weightedExpIntegral (alpha beta : ℝ)
    (ha : 0 ≤ alpha) (hb : 0 < beta) :
    (∫ y in Ioi (0 : ℝ), beta * Real.exp (-beta*y) * Real.exp (-alpha*y)) =
      beta / (alpha+beta) := by
  sorry
