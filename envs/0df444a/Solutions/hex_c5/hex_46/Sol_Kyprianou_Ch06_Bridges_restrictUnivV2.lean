-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.restrictUnivV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:29:04.623162+00:00
-- url     : https://prove2.me/submissions/17d5ee43-71b7-45bc-a5d1-46d106dd2db4

import Mathlib
set_option autoImplicit false
open MeasureTheory
theorem solution (α : Type) [MeasurableSpace α] (μ : Measure α) : μ.restrict Set.univ = μ := by
  simp
