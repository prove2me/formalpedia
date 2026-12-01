-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftLeTrans4V2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:58:19.25474+00:00
-- url     : https://prove2.me/submissions/14e494d6-6b42-4e83-b64d-c1202665fa89

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a b c d : NNReal) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : a ≤ d := by
  exact le_trans hab (le_trans hbc hcd)
