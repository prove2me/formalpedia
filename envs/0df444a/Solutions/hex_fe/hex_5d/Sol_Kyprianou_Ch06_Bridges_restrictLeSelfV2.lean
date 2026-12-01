-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.restrictLeSelfV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:31:11.588907+00:00
-- url     : https://prove2.me/submissions/f146ce26-b893-4cae-87f5-dffe70bd2a0c

import Mathlib
set_option autoImplicit false
open MeasureTheory
theorem solution (α : Type) [MeasurableSpace α] (μ : Measure α) (S : Set α) : μ.restrict S ≤ μ := by
  exact Measure.restrict_le_self
