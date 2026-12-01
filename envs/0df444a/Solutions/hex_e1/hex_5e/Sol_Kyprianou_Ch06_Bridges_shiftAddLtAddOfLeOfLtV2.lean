-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftAddLtAddOfLeOfLtV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:36:40.015213+00:00
-- url     : https://prove2.me/submissions/3e4f49de-adc3-43f3-9393-2e3d7d6c12f7

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a b c d : NNReal) (hab : a ≤ b) (hcd : c < d) : a + c < b + d := by
  exact add_lt_add_of_le_of_lt hab hcd
