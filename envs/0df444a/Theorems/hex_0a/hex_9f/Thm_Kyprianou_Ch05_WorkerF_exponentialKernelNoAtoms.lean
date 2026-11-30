-- Prove2me | Theorems.hex_0a.hex_9f.Thm_Kyprianou_Ch05_WorkerF_exponentialKernelNoAtoms
-- name    : Kyprianou.Ch05.WorkerF.exponentialKernelNoAtoms
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:27:25.199132+00:00
-- url     : https://prove2.me/theorems/0a9f2ce7-45ab-5f16-a789-f7201741dfd0
-- title:
--   exponentialKernelNoAtoms
-- statement:
--   A measure with a Lebesgue density has no atoms.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Mathlib
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.exponentialKernelNoAtoms
    (g : ℝ → ℝ≥0∞) (u : ℝ) :
    ((volume : Measure ℝ).restrict (Ioi 0)).withDensity g {u} = 0  := by
  sorry
