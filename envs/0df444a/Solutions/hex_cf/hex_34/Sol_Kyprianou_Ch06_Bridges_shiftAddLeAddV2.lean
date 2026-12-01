-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftAddLeAddV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:23:33.74987+00:00
-- url     : https://prove2.me/submissions/1ecc77fb-42a1-4126-b8b1-ea68695e055d

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a b c d : NNReal) (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  exact add_le_add hab hcd
