-- Prove2me | Theorems.hex_14.hex_eb.Thm_Besicovitch_Example_hausdorffMeasure_graphMap_image_le_of_isOpen
-- name    : Besicovitch.Example.hausdorffMeasure_graphMap_image_le_of_isOpen
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:59:47.191302+00:00
-- url     : https://prove2.me/theorems/14ebc39e-56bf-5e79-96e5-c87cb706aebf
-- title:
--   Example: hausdorff Measure graph Map image le of is Open
-- statement:
--   **(B≤ on open sets)**
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Hull.lean#L110-L119
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Hull.lean#L110-L119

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

theorem Besicovitch.Example.hausdorffMeasure_graphMap_image_le_of_isOpen {U : Set ℝ} (hU : IsOpen U) :
    μH[1] (graphMap '' U) ≤ 2 * volume U := by sorry
