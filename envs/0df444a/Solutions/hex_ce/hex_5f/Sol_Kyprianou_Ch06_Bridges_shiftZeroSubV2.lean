-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftZeroSubV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:03:56.636152+00:00
-- url     : https://prove2.me/submissions/f54fc14e-1283-4c35-800c-580802941f99

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a : NNReal) : a - 0 = a := by
  simp
