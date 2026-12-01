-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.subSelfRealV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:05:00.540985+00:00
-- url     : https://prove2.me/submissions/d35daf9d-1536-45e1-9537-020d0fec2d97

import Mathlib
set_option autoImplicit false
theorem solution
    (a : Real) : a - a = 0 := by
  exact sub_self a
