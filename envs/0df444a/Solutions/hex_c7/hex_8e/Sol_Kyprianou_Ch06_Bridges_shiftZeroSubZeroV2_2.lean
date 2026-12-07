-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.shiftZeroSubZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:20.06982+00:00
-- url     : https://prove2.me/submissions/80f8c3d3-0eba-4099-9423-ffd0cd99954b

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution (a : NNReal) : 0 - a = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
