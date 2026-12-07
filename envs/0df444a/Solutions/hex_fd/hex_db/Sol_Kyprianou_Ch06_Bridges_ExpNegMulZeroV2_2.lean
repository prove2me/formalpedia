-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.ExpNegMulZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:45.067298+00:00
-- url     : https://prove2.me/submissions/8f25fb96-4370-4f95-a4bd-01daee55cd4f

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false
theorem solution
    (q : Real) : Real.exp (-(q * 0)) = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
