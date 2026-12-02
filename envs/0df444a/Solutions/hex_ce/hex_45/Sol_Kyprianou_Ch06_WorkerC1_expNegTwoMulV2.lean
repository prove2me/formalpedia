-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.expNegTwoMulV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:42:37.169122+00:00
-- url     : https://prove2.me/submissions/908c4d18-cbd2-4d67-9316-c6b6907a11fc

import Mathlib
set_option autoImplicit false
theorem solution
    (t : Real) : Real.exp (-(2 * t)) = (Real.exp (-t)) ^ 2 := by
  have h : -(2 * t) = (-t) + (-t) := by ring
  rw [h, Real.exp_add, sq]
