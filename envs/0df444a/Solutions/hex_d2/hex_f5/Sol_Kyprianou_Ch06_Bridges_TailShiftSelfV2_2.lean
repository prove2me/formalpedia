-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.TailShiftSelfV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:20.086042+00:00
-- url     : https://prove2.me/submissions/0143ef28-fc1c-4858-9481-bb7a4c0bb88d

import Mathlib.Data.NNReal.Defs
open scoped NNReal
set_option autoImplicit false
theorem solution
    (a : NNReal) : a - a = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
