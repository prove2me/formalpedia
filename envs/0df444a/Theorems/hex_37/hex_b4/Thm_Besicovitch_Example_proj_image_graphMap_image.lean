-- Prove2me | Theorems.hex_37.hex_b4.Thm_Besicovitch_Example_proj_image_graphMap_image
-- name    : Besicovitch.Example.proj_image_graphMap_image
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:57:22.858686+00:00
-- url     : https://prove2.me/theorems/37b43f2e-f134-5ccf-a689-0f1b00783d9b
-- title:
--   Example: proj image graph Map image
-- statement:
--   The first coordinate recovers the base of a piece of the graph.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Plane.lean#L66-L68
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Plane.lean#L66-L68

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

theorem Besicovitch.Example.proj_image_graphMap_image (A : Set ℝ) :
    (fun p : Plane ↦ p 0) '' (graphMap '' A) = A := by sorry
