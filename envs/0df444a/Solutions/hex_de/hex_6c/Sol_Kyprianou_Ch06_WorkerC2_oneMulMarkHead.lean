-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.oneMulMarkHead
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:05:56.320412+00:00
-- url     : https://prove2.me/submissions/60d33946-3711-4908-830a-37fb7ecaa8ae

import Mathlib
set_option autoImplicit false
theorem solution (a : Real) : 1 * a = a :=
  one_mul a
