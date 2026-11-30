-- Prove2me | solution 1 for Erdos274.ExpWeight.W_union_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:58:17.396112+00:00
-- url     : https://prove2.me/submissions/77a55972-a310-455a-b3d3-a83752248cf6

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Group.Indicator
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
public import Theorems.hex_6b.hex_32.Thm_Erdos274_ExpWeight_W_union_add_inter

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.ExpWeight
open scoped ENNReal
open Set
variable {ι : Type*} [Fintype ι]
variable {r : ι → ℝ≥0∞}
namespace Erdos274.ExpWeight
theorem _root_.solution (S T : Set (ι → ℕ)) : W r (S ∪ T) ≤ W r S + W r T := by
  rw [← W_union_add_inter]
  exact le_self_add
end Erdos274.ExpWeight
