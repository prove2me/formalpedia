-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftAddLtAddOfLtOfLeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:33:22.450619+00:00
-- url     : https://prove2.me/submissions/5863f8e5-0553-4c1d-b395-f7ef223a5d16

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a b c d : NNReal) (hab : a < b) (hcd : c ≤ d) : a + c < b + d := by
  exact add_lt_add_of_lt_of_le hab hcd
