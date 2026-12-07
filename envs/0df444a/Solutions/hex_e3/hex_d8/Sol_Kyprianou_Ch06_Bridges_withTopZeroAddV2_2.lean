-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.withTopZeroAddV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:35.533796+00:00
-- url     : https://prove2.me/submissions/52cde9a5-2fcd-4558-99f9-06f91ad26694

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
theorem solution (a : WithTop NNReal) : 0 + a = a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
