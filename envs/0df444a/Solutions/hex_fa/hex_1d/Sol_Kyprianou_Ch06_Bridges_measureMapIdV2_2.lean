-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.measureMapIdV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:07:32.171952+00:00
-- url     : https://prove2.me/submissions/ab9d7d63-c800-4779-88a2-ef1e37991113

import Mathlib.MeasureTheory.Measure.Map
set_option autoImplicit false
open MeasureTheory
theorem solution
    (α : Type) [MeasurableSpace α] (μ : Measure α) :
    Measure.map id μ = μ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
