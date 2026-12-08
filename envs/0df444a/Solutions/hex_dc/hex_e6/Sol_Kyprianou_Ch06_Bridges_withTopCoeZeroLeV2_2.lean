-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.withTopCoeZeroLeV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T02:10:13.59669+00:00
-- url     : https://prove2.me/submissions/a1920f7a-a955-4af3-bc6e-2adcd587e968

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution (a : NNReal) : ((0 : NNReal) : WithTop NNReal) ≤ ((a : NNReal) : WithTop NNReal) := by 
  first | exact le_rfl | exact bot_le | exact le_top
