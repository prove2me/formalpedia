-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.subAddCancelDiff
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:45:57.257395+00:00
-- url     : https://prove2.me/submissions/d349e749-8b3d-4c26-814a-1c4bd2f70eda

import Mathlib
set_option autoImplicit false
theorem solution (a b : Real) : a + b - b = a := by
  ring
