-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.measureUnivV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T07:07:19.545159+00:00
-- url     : https://prove2.me/submissions/a06662f1-5e03-45c3-a1ac-499bdd3cacb6

import Mathlib
set_option autoImplicit false
open MeasureTheory
theorem solution (α : Type) [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] : μ Set.univ = 1 := by
  simp
