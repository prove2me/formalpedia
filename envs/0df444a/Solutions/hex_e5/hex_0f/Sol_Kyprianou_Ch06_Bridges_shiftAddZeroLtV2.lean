-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftAddZeroLtV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:43:56.460653+00:00
-- url     : https://prove2.me/submissions/02ddb65e-e5e0-4518-a0cf-65e24dcd8703

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a b : NNReal) (h : a < b) : a + 0 < b + 0 := by
  simpa using h
