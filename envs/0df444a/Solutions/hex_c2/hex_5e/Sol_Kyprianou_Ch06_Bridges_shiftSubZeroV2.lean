-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftSubZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:54:05.334032+00:00
-- url     : https://prove2.me/submissions/fbed6278-2f9f-4e6c-bcb4-3983588c078f

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a : NNReal) : a - 0 = a := by
  simp
