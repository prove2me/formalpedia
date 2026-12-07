-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.shiftZeroSubV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:20.164104+00:00
-- url     : https://prove2.me/submissions/6f9c1071-3582-4c0e-b7a7-c5faa273d72d

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution (a : NNReal) : a - 0 = a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
