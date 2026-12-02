-- Prove2me | Theorems.hex_27.hex_be.Thm_Besicovitch_Example_hausdorffMeasure_graphMap_image_cellHull_le
-- name    : Besicovitch.Example.hausdorffMeasure_graphMap_image_cellHull_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:59:40.058028+00:00
-- url     : https://prove2.me/theorems/27be2279-ee49-5a4e-b28a-a4f3d0d70fa1
-- title:
--   Example: hausdorff Measure graph Map image cell Hull le
-- statement:
--   The Example construction uses the hausdorff Measure graph Map image cell Hull le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Hull.lean#L97-L107
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Hull.lean#L97-L107

module
public import Definitions.hex_88.hex_ef.Def_Besicovitch_Example_Cover
public import Mathlib.MeasureTheory.Measure.Regular
public import Definitions.hex_7d.hex_66.Def_Besicovitch_Example_Hull
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Besicovitch Besicovitch.Example

theorem Besicovitch.Example.hausdorffMeasure_graphMap_image_cellHull_le (n : ℕ) (U : Set ℝ) :
    μH[1] (graphMap '' cellHull n U) ≤ 2 * volume (cellHull n U) := by sorry
