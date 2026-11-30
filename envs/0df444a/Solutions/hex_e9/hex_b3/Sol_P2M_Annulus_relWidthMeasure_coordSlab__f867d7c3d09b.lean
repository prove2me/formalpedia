-- Prove2me | solution 1 for P2M_Annulus_relWidthMeasure_coordSlab__f867d7c3d09b
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:17:03.639335+00:00
-- url     : https://prove2.me/submissions/ecec8995-d2f9-4186-b98c-6164a6cda9ff

module
public import Mathlib
public import Definitions.hex_67.hex_b6.Def_PlanksLean_Annulus
public import Theorems.hex_7c.hex_e4.Thm_Annulus_relWidthMeasure_coordSlab

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution (a b : ℝ) :
    relWidthMeasure {y : Plane | a ≤ y 0 ∧ y 0 ≤ b} =
      ENNReal.ofReal (1 / 2) * volume (Ioo (-1 : ℝ) 1 ∩ Icc a b) := by
  rw [relWidthMeasure_coordSlab, lintegral_indicator_const measurableSet_Ioo,
    Measure.restrict_apply measurableSet_Ioo]
end Annulus
