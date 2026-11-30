-- Prove2me | solution 1 for BooleanIsoperimetry.one_le_binomPrefix_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:23:03.491328+00:00
-- url     : https://prove2.me/submissions/2765f842-f9fa-4bf3-8b2d-bc2115019608

module
public import Definitions.hex_7f.hex_2f.Def_LeanPool_BooleanIsoperimetry_Cascade
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
public import Definitions.hex_36.hex_90.Def_LeanPool_BooleanIsoperimetry_Macaulay
public import Theorems.hex_fc.hex_78.Thm_BooleanIsoperimetry_binomPrefix_mono
public import Theorems.hex_d2.hex_3a.Thm_BooleanIsoperimetry_binomPrefix_succ
public import Theorems.hex_60.hex_2c.Thm_BooleanIsoperimetry_binomPrefix_zero
public import Theorems.hex_a2.hex_f1.Thm_BooleanIsoperimetry_mem_neighborhood_iff
attribute [local simp] BooleanIsoperimetry.mem_neighborhood_iff



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open BooleanIsoperimetry
namespace BooleanIsoperimetry
theorem _root_.solution (n r : ℕ) : 1 ≤ binomPrefix n (r + 1) := by
  induction r with
  | zero => simp [binomPrefix_succ, binomPrefix_zero]
  | succ r ih =>
      exact le_trans ih (binomPrefix_mono n (Nat.succ_le_succ (Nat.le_succ r)))
end BooleanIsoperimetry
