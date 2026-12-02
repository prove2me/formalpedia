-- Prove2me | Theorems.hex_27.hex_b3.Thm_Besicovitch_Example_graphMap_eq_of_apply_one
-- name    : Besicovitch.Example.graphMap_eq_of_apply_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:02:04.30116+00:00
-- url     : https://prove2.me/theorems/27b30e47-83a2-5c97-9f42-03d0645917b9
-- title:
--   Example: graph Map eq of apply one
-- statement:
--   A point whose second coordinate is `g` of its first lies on the graph over that first
--   coordinate.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Reduction.lean#L44-L48
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Reduction.lean#L44-L48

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

theorem Besicovitch.Example.graphMap_eq_of_apply_one {p : Plane} (h : p 1 = besicovitchFun (p 0)) :
    graphMap (p 0) = p := by sorry
