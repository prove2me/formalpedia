-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.TailLeAddLeftV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T13:14:09.254496+00:00
-- url     : https://prove2.me/submissions/a507d9d5-7242-40ca-be1f-95c2a3a3c06b

import Mathlib
open scoped NNReal
set_option autoImplicit false

theorem solution (a s : NNReal) : s ≤ a + s := by
  simp
