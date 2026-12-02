-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.mulCommRealV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:45:28.750276+00:00
-- url     : https://prove2.me/submissions/6248b377-b4ce-4ade-b02c-11e597736289

import Mathlib
set_option autoImplicit false
theorem solution
    (a b : Real) : a * b = b * a := by
  exact mul_comm a b
