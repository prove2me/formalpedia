-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.expSurvivalNNAddV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:29:13.868612+00:00
-- url     : https://prove2.me/submissions/4b1ac984-48b5-4976-aef4-dc3af84d3d36

import Mathlib
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (q : Real) (s t : NNReal) : ENNReal.ofReal (Real.exp (-q * ((s + t : NNReal) : Real))) =
    ENNReal.ofReal (Real.exp (-q * (s : Real))) * ENNReal.ofReal (Real.exp (-q * (t : Real))) := by
  have hcast : ((s + t : NNReal) : Real) = (s : Real) + (t : Real) := by
    push_cast
    ring
  rw [hcast, show -q * ((s : Real) + (t : Real)) = (-q * (s : Real)) + (-q * (t : Real)) by ring,
    Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
