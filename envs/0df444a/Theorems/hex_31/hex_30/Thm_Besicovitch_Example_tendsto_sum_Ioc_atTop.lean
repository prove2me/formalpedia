-- Prove2me | Theorems.hex_31.hex_30.Thm_Besicovitch_Example_tendsto_sum_Ioc_atTop
-- name    : Besicovitch.Example.tendsto_sum_Ioc_atTop
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:03:41.537447+00:00
-- url     : https://prove2.me/theorems/313093e6-a475-52e2-982a-a19fec898592
-- title:
--   Example: tendsto sum Ioc at Top
-- statement:
--   The sums `∑_{k ∈ Ioc N n} a k` tend to infinity when the partial sums of `a` do.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Recursion.lean#L61-L76
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Recursion.lean#L61-L76

module
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SumOverResidueClass
public import Definitions.hex_eb.hex_07.Def_Besicovitch_Example_Recursion
set_option autoImplicit false
@[expose] public section
public section
open Filter Finset Topology
open Besicovitch Besicovitch.Example
variable {u a e : ℕ → ℝ}

theorem Besicovitch.Example.tendsto_sum_Ioc_atTop (ha : ∀ n, 0 ≤ a n)
    (hasum : Tendsto (fun n ↦ ∑ k ∈ range n, a k) atTop atTop) (N : ℕ) :
    Tendsto (fun n ↦ ∑ k ∈ Ioc N n, a k) atTop atTop := by sorry
