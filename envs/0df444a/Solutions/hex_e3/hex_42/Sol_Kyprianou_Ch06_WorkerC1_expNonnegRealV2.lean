-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.expNonnegRealV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:06:31.978843+00:00
-- url     : https://prove2.me/submissions/3d6ef46b-7c71-42bf-aefa-5c46db6dc909

import Mathlib
set_option autoImplicit false
theorem solution
    (x : Real) : 0 ≤ Real.exp x := by
  exact le_of_lt (Real.exp_pos x)
