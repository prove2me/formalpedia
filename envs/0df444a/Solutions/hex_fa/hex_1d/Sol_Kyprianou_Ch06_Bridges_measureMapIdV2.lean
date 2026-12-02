-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.measureMapIdV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T11:19:03.950084+00:00
-- url     : https://prove2.me/submissions/6a1d96cb-1285-42ea-b3df-e1ae18384cc9

import Mathlib.MeasureTheory.Measure.Map
set_option autoImplicit false
open MeasureTheory
theorem solution (α : Type) [MeasurableSpace α] (μ : Measure α) :
    Measure.map id μ = μ := by
  simp
