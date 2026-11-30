-- Prove2me | Theorems.hex_36.hex_97.Thm_Erdos274_SevenClosure_w_ne_zero
-- name    : Erdos274.SevenClosure.w_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:05:38.732377+00:00
-- url     : https://prove2.me/theorems/36974bae-11ab-466d-9c00-803799ab50b7
-- title:
--   Seven Closure: w ne zero
-- statement:
--   The Seven Closure construction uses the w ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExpWeight.lean#L261-L261
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExpWeight.lean#L261-L261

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

theorem Erdos274.SevenClosure.w_ne_zero (hr0 : ∀ k, r k ≠ 0) (z : ι → ℕ) : w r z ≠ 0 := by sorry
