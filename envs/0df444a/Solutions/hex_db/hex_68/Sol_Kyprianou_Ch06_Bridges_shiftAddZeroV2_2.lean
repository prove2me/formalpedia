-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.shiftAddZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:20.420421+00:00
-- url     : https://prove2.me/submissions/c5f971a3-1b82-410c-9fd4-56782846fcca

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution (s : NNReal) : s + 0 = s := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
