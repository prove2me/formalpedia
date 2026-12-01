-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftZeroSubZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:29:17.328283+00:00
-- url     : https://prove2.me/submissions/637fec93-a428-42d1-8a70-844466e72330

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a : NNReal) : 0 - a = 0 := by
  simp
