-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.measureRestrictRestrictV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T11:05:48.083503+00:00
-- url     : https://prove2.me/submissions/2773a566-9293-47f8-8e7b-c71c1957b914

import Mathlib
set_option autoImplicit false
open MeasureTheory
theorem solution (α : Type) [MeasurableSpace α] (μ : Measure α) (s t : Set α)
    (ht : MeasurableSet t) :
    (μ.restrict s).restrict t = μ.restrict (s ∩ t) := by
  rw [Measure.restrict_restrict ht, Set.inter_comm]
