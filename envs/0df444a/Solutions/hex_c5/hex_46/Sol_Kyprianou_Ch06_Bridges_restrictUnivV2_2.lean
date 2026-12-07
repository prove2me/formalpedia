-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.restrictUnivV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:26:03.685504+00:00
-- url     : https://prove2.me/submissions/eeacc1e2-83ce-47a4-9060-dfeefcfefcf6

import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.SetSemiring
set_option autoImplicit false
open MeasureTheory
theorem solution (α : Type) [MeasurableSpace α] (μ : MeasureTheory.Measure α) : MeasureTheory.Measure.restrict μ Set.univ = μ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
