-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.disjointRestrictAddV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T05:28:41.198893+00:00
-- url     : https://prove2.me/submissions/50629b66-207b-4d22-91b0-fc032f89fd75

import Mathlib
set_option autoImplicit false
open MeasureTheory
theorem solution (α : Type) [MeasurableSpace α] (μ : MeasureTheory.Measure α) (S T : Set α) (hD : Disjoint S T) (hS : MeasurableSet S) : MeasureTheory.Measure.restrict μ (S ∪ T) = MeasureTheory.Measure.restrict μ S + MeasureTheory.Measure.restrict μ T := by
  rw [Set.union_comm S T, MeasureTheory.Measure.restrict_union hD.symm hS, add_comm]
