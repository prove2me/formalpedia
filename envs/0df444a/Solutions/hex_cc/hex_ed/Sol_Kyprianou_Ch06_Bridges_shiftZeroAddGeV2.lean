-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftZeroAddGeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:02:49.573919+00:00
-- url     : https://prove2.me/submissions/9718193a-c5be-4418-9792-659d38d13c8d

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a : NNReal) : a ≤ 0 + a := by
  simp
