-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftLeOfLtOfLeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:33:04.992431+00:00
-- url     : https://prove2.me/submissions/c8a51e0b-ee2c-4851-9567-d0b17fb56c4c

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a b c : NNReal) (hab : a < b) (hbc : b ≤ c) : a ≤ c := by
  exact le_trans (le_of_lt hab) hbc
