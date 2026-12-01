-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.truncatedMeanLowerNonneg
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:36:27.402412+00:00
-- url     : https://prove2.me/submissions/948cfc07-d933-45a6-80a0-d4a6673389e3

import Mathlib
set_option autoImplicit false
theorem solution
    (t : Real) (ht : 0 ≤ t) : 0 ≤ 1 - Real.exp (-t) := by
  have hle : Real.exp (-t) ≤ 1 := by
    have hneg : -t ≤ 0 := by linarith
    exact (Real.exp_le_one_iff.mpr hneg)
  linarith
