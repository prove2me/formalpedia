-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftCoeLtRealV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:42:20.390549+00:00
-- url     : https://prove2.me/submissions/ecfd62d5-07b4-4918-81d0-c0cb9f8163d1

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a b : NNReal) (h : a < b) : (a : Real) < (b : Real) := by
  exact_mod_cast h
