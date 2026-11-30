-- Prove2me | Theorems.hex_01.hex_b7.Thm_Erdos274_SevenClosure_W_biUnion_le
-- name    : Erdos274.SevenClosure.W_biUnion_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T18:51:20.318686+00:00
-- url     : https://prove2.me/theorems/01b73145-641d-5899-a5a8-b6b0d27c5d78
-- title:
--   Seven Closure: W bi Union le
-- statement:
--   The Seven Closure construction uses the W bi Union le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExpWeight.lean#L247-L249
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExpWeight.lean#L247-L249

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Group.Indicator
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.SevenClosure
open Set ExpWeight
open scoped ENNReal
variable {ι κ : Type*} [Fintype ι] {r : ι → ℝ≥0∞}

theorem Erdos274.SevenClosure.W_biUnion_le {α : Type*} (r : ι → ℝ≥0∞) (s : Finset α)
    (S : α → Set (ι → ℕ)) :
    W r (⋃ x ∈ s, S x) ≤ ∑ x ∈ s, W r (S x) := by sorry
