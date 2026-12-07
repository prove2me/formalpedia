-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.withTopCoeOneV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:45.921749+00:00
-- url     : https://prove2.me/submissions/f3e6e701-810b-4742-af76-23cb7f02d74c

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
theorem solution : ((1 : NNReal) : WithTop NNReal) = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
