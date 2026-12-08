-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.shiftMulNonnegV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T02:02:39.231319+00:00
-- url     : https://prove2.me/submissions/45e08c21-4045-4665-b34f-2a4afc3190f5

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution (a b : NNReal) : 0 ≤ a * b := by 
  first | exact le_rfl | exact bot_le | exact le_top
