-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.eqReflNNRealV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:26:55.340158+00:00
-- url     : https://prove2.me/submissions/bc04f111-6892-424c-a307-8f12d2487995

import Mathlib
set_option autoImplicit false
theorem solution
    (a : NNReal) : a = a := by
  rfl
