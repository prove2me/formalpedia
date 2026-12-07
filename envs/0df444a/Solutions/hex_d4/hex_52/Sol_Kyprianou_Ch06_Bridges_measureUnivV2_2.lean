-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.measureUnivV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:24:17.874494+00:00
-- url     : https://prove2.me/submissions/108ac6c8-0a44-4eae-b5e7-5adbcb343796

import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
set_option autoImplicit false
open MeasureTheory
theorem solution (α : Type) [MeasurableSpace α] (μ : MeasureTheory.Measure α) [IsProbabilityMeasure μ] : μ Set.univ = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
