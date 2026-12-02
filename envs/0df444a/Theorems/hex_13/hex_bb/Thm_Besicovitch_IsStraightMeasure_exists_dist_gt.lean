-- Prove2me | Theorems.hex_13.hex_bb.Thm_Besicovitch_IsStraightMeasure_exists_dist_gt
-- name    : Besicovitch.IsStraightMeasure.exists_dist_gt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:11:52.106309+00:00
-- url     : https://prove2.me/theorems/13bbb52d-a884-5e7f-85f1-a86f696741c7
-- title:
--   Is Straight Measure: exists dist gt
-- statement:
--   A straight set whose mass exceeds `a` contains two points more than `a` apart.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/BPC/Basic.lean#L117-L128
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/BPC/Basic.lean#L117-L128

module
public import Definitions.hex_63.hex_0a.Def_Besicovitch_BPC_Defs
public import Definitions.hex_8d.hex_96.Def_Besicovitch_BPC_Basic
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open Besicovitch
variable {X : Type*} [PseudoEMetricSpace X] {s t : Set X}

theorem Besicovitch.IsStraightMeasure.exists_dist_gt {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    {μ : Measure Y} (hμ : IsStraightMeasure μ) {s : Set Y}
    (hs : MeasurableSet s) {a : ℝ} (ha : ENNReal.ofReal a < μ s) :
    ∃ x ∈ s, ∃ y ∈ s, a < dist x y := by sorry
