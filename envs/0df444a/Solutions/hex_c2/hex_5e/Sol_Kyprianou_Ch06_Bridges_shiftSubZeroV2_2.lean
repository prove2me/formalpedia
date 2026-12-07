-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.shiftSubZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:20.193828+00:00
-- url     : https://prove2.me/submissions/bcfb0647-71fa-41a2-9616-310a150762be

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution (a : NNReal) : a - 0 = a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
