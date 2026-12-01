-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.expMonoFromLeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:49:31.577934+00:00
-- url     : https://prove2.me/submissions/f4b90b9d-786b-4b23-8bd4-a61394bbcafa

import Mathlib
set_option autoImplicit false
theorem solution
    (s t : Real) (h : s ≤ t) :
    Real.exp (-t) ≤ Real.exp (-s) := by
  apply Real.exp_le_exp.mpr
  linarith
