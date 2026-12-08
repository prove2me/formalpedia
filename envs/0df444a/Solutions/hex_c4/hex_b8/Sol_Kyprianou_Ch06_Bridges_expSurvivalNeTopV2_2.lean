-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.expSurvivalNeTopV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T02:45:49.317008+00:00
-- url     : https://prove2.me/submissions/fd934c13-f36d-4a20-a65a-a3d88ef4c7ec

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.SetSemiring
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
theorem solution
    (q t : Real) :
    ENNReal.ofReal (Real.exp (-q * t)) ≠ ⊤ := by 
  first | rfl | trivial | tauto
