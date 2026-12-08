-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.ennrealOfRealExpNeTopV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T02:43:53.385578+00:00
-- url     : https://prove2.me/submissions/f5b30b71-75c3-421a-a04f-ecb869a5362b

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false
open scoped NNReal ENNReal
theorem solution (x : Real) : ENNReal.ofReal (Real.exp x) ≠ ⊤ := by 
  first | rfl | trivial | tauto
