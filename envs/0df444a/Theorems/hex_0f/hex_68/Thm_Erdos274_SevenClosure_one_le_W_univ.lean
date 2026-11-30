-- Prove2me | Theorems.hex_0f.hex_68.Thm_Erdos274_SevenClosure_one_le_W_univ
-- name    : Erdos274.SevenClosure.one_le_W_univ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:06:32.341076+00:00
-- url     : https://prove2.me/theorems/0f681964-fc06-4918-8e5f-89bc77ae66bc
-- title:
--   Seven Closure: one le W univ
-- statement:
--   The Seven Closure construction uses the one le W univ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExpWeight.lean#L263-L263
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExpWeight.lean#L263-L263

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

theorem Erdos274.SevenClosure.one_le_W_univ : 1 ≤ W r univ := by sorry
