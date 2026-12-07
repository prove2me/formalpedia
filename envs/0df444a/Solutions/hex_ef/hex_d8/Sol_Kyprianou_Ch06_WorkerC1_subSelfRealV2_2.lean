-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC1.subSelfRealV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:13.639887+00:00
-- url     : https://prove2.me/submissions/a8bab4c8-2d8c-4c2c-8b2e-9db12a2ee9fb

import Mathlib
set_option autoImplicit false
theorem solution
    (a : Real) : a - a = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
