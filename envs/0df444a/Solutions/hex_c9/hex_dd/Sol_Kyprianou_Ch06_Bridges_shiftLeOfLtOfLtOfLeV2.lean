-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftLeOfLtOfLtOfLeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:04:57.431209+00:00
-- url     : https://prove2.me/submissions/c088fdb9-ac81-4c15-81e6-56937223aa03

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a b c d : NNReal) (hab : a < b) (hbc : b < c) (hcd : c ≤ d) : a ≤ d := by
  exact le_trans (le_of_lt (lt_trans hab hbc)) hcd
