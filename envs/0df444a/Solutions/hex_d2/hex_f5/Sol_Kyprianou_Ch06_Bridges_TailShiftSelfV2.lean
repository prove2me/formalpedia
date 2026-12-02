-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.TailShiftSelfV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T13:06:14.316776+00:00
-- url     : https://prove2.me/submissions/908dc92e-104e-469a-8153-01b127a74366

import Mathlib
open scoped NNReal
set_option autoImplicit false

theorem solution (a : NNReal) : a - a = 0 := by
  simp
