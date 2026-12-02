-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.subZeroRealV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:55:25.671191+00:00
-- url     : https://prove2.me/submissions/42bc0c04-e3c8-4e05-b003-750220f28ef8

import Mathlib
set_option autoImplicit false
theorem solution
    (a : Real) : a - 0 = a := by
  exact sub_zero a
