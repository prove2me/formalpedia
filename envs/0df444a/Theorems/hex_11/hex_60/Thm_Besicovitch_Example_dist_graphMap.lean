-- Prove2me | Theorems.hex_11.hex_60.Thm_Besicovitch_Example_dist_graphMap
-- name    : Besicovitch.Example.dist_graphMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:57:21.181619+00:00
-- url     : https://prove2.me/theorems/11604db6-44c2-575f-8702-6078588c2f57
-- title:
--   Example: dist graph Map
-- statement:
--   The distance between two points of the graph.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Plane.lean#L50-L54
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Plane.lean#L50-L54

module
public import Definitions.hex_ee.hex_d3.Def_Besicovitch_Example_Graph
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_2b.hex_9d.Def_Besicovitch_Example_Plane
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example

theorem Besicovitch.Example.dist_graphMap (x y : ℝ) :
    dist (graphMap x) (graphMap y) =
      √((x - y) ^ 2 + (besicovitchFun x - besicovitchFun y) ^ 2) := by sorry
