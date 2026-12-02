-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ExpNegMulZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T13:50:26.442439+00:00
-- url     : https://prove2.me/submissions/02f5b130-4d98-4893-b8a1-3a9344d6605c

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false

theorem solution (q : Real) : Real.exp (-(q * 0)) = 1 := by
  simp
