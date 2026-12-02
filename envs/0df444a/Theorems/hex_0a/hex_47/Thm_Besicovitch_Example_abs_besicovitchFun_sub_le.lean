-- Prove2me | Theorems.hex_0a.hex_47.Thm_Besicovitch_Example_abs_besicovitchFun_sub_le
-- name    : Besicovitch.Example.abs_besicovitchFun_sub_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:57:06.956412+00:00
-- url     : https://prove2.me/theorems/0a47318c-fabb-5860-9877-45d57d901b76
-- title:
--   Example: abs besicovitch Fun sub le
-- statement:
--   **(E1)** Inside a level-`n` cell, `g` varies by at most `4 * cellLength (n+1) / (n+1)`.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Graph.lean#L264-L271
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Graph.lean#L264-L271

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Definitions.hex_ee.hex_d3.Def_Besicovitch_Example_Graph
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Finset
open Besicovitch Besicovitch.Example

theorem Besicovitch.Example.abs_besicovitchFun_sub_le {n : ℕ} {x y : ℝ} (h : cellIndex n x = cellIndex n y) :
    |besicovitchFun x - besicovitchFun y| ≤ 4 * cellLength (n + 1) / (n + 1) := by sorry
