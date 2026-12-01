-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftAddZeroGeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:27:06.502968+00:00
-- url     : https://prove2.me/submissions/0203bc19-25dd-4c1e-89a0-85de69b0e41d

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a : NNReal) : a ≤ a + 0 := by
  simp
