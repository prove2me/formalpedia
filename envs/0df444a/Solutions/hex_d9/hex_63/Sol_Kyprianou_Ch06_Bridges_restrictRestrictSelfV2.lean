-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.restrictRestrictSelfV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:40:26.43385+00:00
-- url     : https://prove2.me/submissions/2c308343-5ed5-466f-a14a-aaeb81d0d76c

import Mathlib
set_option autoImplicit false
open MeasureTheory

theorem solution (α : Type) [MeasurableSpace α] (μ : Measure α)
    (S : Set α) : (μ.restrict S).restrict S = μ.restrict S :=
  Measure.restrict_restrict_of_subset le_rfl
