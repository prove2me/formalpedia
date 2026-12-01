-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftAddZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:04:05.313522+00:00
-- url     : https://prove2.me/submissions/32e76365-8e7d-4db5-9375-c237518398cc

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (s : NNReal) : s + 0 = s := by
  simp
