-- Prove2me | Theorems.hex_01.hex_94.Thm_Besicovitch_Example_hausdorffMeasure_image_le_volume_image
-- name    : Besicovitch.Example.hausdorffMeasure_image_le_volume_image
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:02:56.122973+00:00
-- url     : https://prove2.me/theorems/0194c30e-342c-5640-88a0-06d551a39e0a
-- title:
--   Example: hausdorff Measure image le volume image
-- statement:
--   The curve over a piece of its preimage of `Π` has `μH[1]`-measure at most twice the Lebesgue
--   measure of the first coordinates.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Reduction.lean#L97-L101
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Reduction.lean#L97-L101

module
public import Definitions.hex_7d.hex_66.Def_Besicovitch_Example_Hull
public import Definitions.hex_f2.hex_f9.Def_Besicovitch_Example_Measurable
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Function.Jacobian
public import Definitions.hex_ec.hex_16.Def_Besicovitch_Example_Reduction
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example

theorem Besicovitch.Example.hausdorffMeasure_image_le_volume_image {f : ℝ → Plane} {S : Set ℝ}
    (hS : S ⊆ f ⁻¹' besicovitchSet) :
    μH[1] (f '' S) ≤ 2 * volume ((fun t ↦ f t 0) '' S) := by sorry
