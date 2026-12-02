-- Prove2me | Theorems.hex_24.hex_56.Thm_Besicovitch_Example_diam_graphMap_image_cell_le
-- name    : Besicovitch.Example.diam_graphMap_image_cell_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:58:01.366295+00:00
-- url     : https://prove2.me/theorems/245640c3-6785-5799-8625-911b27e199ce
-- title:
--   Example: diam graph Map image cell le
-- statement:
--   The graph over a level-`n ≥ 1` cell has diameter at most twice the cell length.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Plane.lean#L101-L128
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Plane.lean#L101-L128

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

theorem Besicovitch.Example.diam_graphMap_image_cell_le {n : ℕ} (hn : 1 ≤ n) (i : ℤ) :
    Metric.ediam (graphMap '' cell n i) ≤ ENNReal.ofReal (2 * cellLength n) := by sorry
