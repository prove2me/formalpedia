-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.addMulExpandMeasure
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:32:23.185151+00:00
-- url     : https://prove2.me/submissions/6dac912c-9cef-40bf-a873-f1c9e2eef65a

import Mathlib
set_option autoImplicit false
theorem solution (a b p : Real) :
    (a + b) * p = a * p + b * p := by
  ring
