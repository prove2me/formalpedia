-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.measureRestrictBotV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:08:12.558565+00:00
-- url     : https://prove2.me/submissions/2ecef4f5-50e9-4deb-b329-d8a5bb3c4a92

import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
set_option autoImplicit false
open MeasureTheory
theorem solution
    (α : Type) [MeasurableSpace α] (μ : Measure α) :
    μ.restrict (∅ : Set α) = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
