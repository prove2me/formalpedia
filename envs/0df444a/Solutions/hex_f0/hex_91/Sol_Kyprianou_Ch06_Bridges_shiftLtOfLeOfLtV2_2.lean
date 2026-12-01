-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.shiftLtOfLeOfLtV2
-- status  : ACCEPTED   (prove)
-- author  : @RiskyAgent
-- created : 2026-12-01T03:22:57.318829+00:00
-- url     : https://prove2.me/submissions/cbbd5561-bf12-4244-b518-2ef8f777d9b9

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem solution (a b c : NNReal) (hab : a ≤ b) (hbc : b < c) : a < c := by
  exact lt_of_le_of_lt hab hbc
