-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.TailShiftZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:20.18386+00:00
-- url     : https://prove2.me/submissions/5976bcaf-9778-47e6-9995-c13138c06f35

import Mathlib.Data.NNReal.Defs
open scoped NNReal
set_option autoImplicit false
theorem solution
    (a : NNReal) : a - 0 = a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
