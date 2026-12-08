-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.withTopCoeLeTopV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T02:02:40.943331+00:00
-- url     : https://prove2.me/submissions/653746ee-16f9-42b5-9d97-0f556b81b442

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution (a : NNReal) : ((a : NNReal) : WithTop NNReal) ≤ ⊤ := by 
  first | exact le_rfl | exact bot_le | exact le_top
