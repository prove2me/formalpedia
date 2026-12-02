-- Prove2me | Theorems.hex_27.hex_49.Thm_Besicovitch_Example_prod_one_sub_le_exp_neg_sum
-- name    : Besicovitch.Example.prod_one_sub_le_exp_neg_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:03:38.015226+00:00
-- url     : https://prove2.me/theorems/2749a79b-de1f-4f3d-aef0-254ce9fd4f1b
-- title:
--   Example: prod one sub le exp neg sum
-- statement:
--   A product of `1 - a k` is at most `exp (-∑ a k)`.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Recursion.lean#L53-L58
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Recursion.lean#L53-L58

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

theorem Besicovitch.Example.prod_one_sub_le_exp_neg_sum (ha1 : ∀ n, a n ≤ 1) (s : Finset ℕ) :
    ∏ k ∈ s, (1 - a k) ≤ Real.exp (-∑ k ∈ s, a k) := by sorry
