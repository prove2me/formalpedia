-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.survivalENNRealZeroV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T14:16:01.375662+00:00
-- url     : https://prove2.me/submissions/c7a141f6-6822-49f8-8291-fe0200f9cba2

import Mathlib
set_option autoImplicit false
open Real MeasureTheory
open scoped ENNReal

theorem solution
    (q : Real) : ENNReal.ofReal (Real.exp (-q * (0 : Real))) = 1 := by
  have h : -q * (0 : Real) = 0 := by ring
  rw [h, Real.exp_zero, ENNReal.ofReal_one]
