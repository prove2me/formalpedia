-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.ofRealExpZeroEqOne
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:39:32.509701+00:00
-- url     : https://prove2.me/submissions/7e1118c9-9a83-4d2e-bdce-4667396b8de5

import Mathlib
set_option autoImplicit false
theorem solution :
    ENNReal.ofReal (Real.exp 0) = 1 := by
  simp
