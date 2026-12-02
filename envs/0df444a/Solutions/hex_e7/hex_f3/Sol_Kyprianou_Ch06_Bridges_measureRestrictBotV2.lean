-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.measureRestrictBotV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T11:18:47.019305+00:00
-- url     : https://prove2.me/submissions/3c68235a-7d7e-4336-8da1-22962797e03c

import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
set_option autoImplicit false
open MeasureTheory
theorem solution (α : Type) [MeasurableSpace α] (μ : Measure α) : μ.restrict ∅ = 0 := by
  simp
