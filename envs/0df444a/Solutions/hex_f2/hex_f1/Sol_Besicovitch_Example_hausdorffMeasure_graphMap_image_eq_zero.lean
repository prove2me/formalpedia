-- Prove2me | solution 1 for Besicovitch.Example.hausdorffMeasure_graphMap_image_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:14:37.139152+00:00
-- url     : https://prove2.me/submissions/9773af1c-48d5-44ea-bf50-18718574ff82

module
public import Definitions.hex_88.hex_ef.Def_Besicovitch_Example_Cover
public import Mathlib.MeasureTheory.Measure.Regular
public import Definitions.hex_7d.hex_66.Def_Besicovitch_Example_Hull
public import Theorems.hex_85.hex_dc.Thm_Besicovitch_Example_hausdorffMeasure_graphMap_image_le

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution {A : Set ℝ} (hA : volume A = 0) :
    μH[1] (graphMap '' A) = 0 := by
  have := hausdorffMeasure_graphMap_image_le A
  rw [hA, mul_zero] at this
  exact nonpos_iff_eq_zero.mp this
end Besicovitch.Example
