-- Prove2me | solution 1 for Erdos274.ExpWeight.W_biUnion_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:31:05.353876+00:00
-- url     : https://prove2.me/submissions/025bcfd9-a9c9-41ec-80d0-c3569b7fac84

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Group.Indicator
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
public import Theorems.hex_9f.hex_13.Thm_Erdos274_ExpWeight_W_empty
attribute [local simp] Erdos274.ExpWeight.W_empty

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.ExpWeight
open scoped ENNReal
open Set
variable {ι : Type*} [Fintype ι]
variable {r : ι → ℝ≥0∞}
variable {ι κ : Type*} [Fintype ι] {r : ι → ℝ≥0∞}
namespace Erdos274.ExpWeight
theorem _root_.solution {α : Type*} (r : ι → ℝ≥0∞) (s : Finset α)
    (S : α → Set (ι → ℕ)) :
    W r (⋃ x ∈ s, S x) ≤ ∑ x ∈ s, W r (S x) := by
  simpa only [W, ← tsum_subtype] using ENNReal.tsum_biUnion_le (w r) s S
end Erdos274.ExpWeight
