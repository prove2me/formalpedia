-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.expTwoMulLeOneMul
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:41:27.860725+00:00
-- url     : https://prove2.me/submissions/9d1373c4-12cb-4ef7-b8ab-a8aaf111f2de

import Mathlib
set_option autoImplicit false
theorem solution
    (d : Real) (hd : 0 ≤ d) :
    Real.exp (-2 * d) ≤ Real.exp (-d) := by
  apply Real.exp_le_exp.mpr
  linarith
