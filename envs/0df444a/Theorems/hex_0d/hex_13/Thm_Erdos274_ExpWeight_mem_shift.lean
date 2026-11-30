-- Prove2me | Theorems.hex_0d.hex_13.Thm_Erdos274_ExpWeight_mem_shift
-- name    : Erdos274.ExpWeight.mem_shift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:12:23.067235+00:00
-- url     : https://prove2.me/theorems/0d131fe3-bd81-46f8-b8ef-fe48fa2a8f80
-- title:
--   Exp Weight: mem shift
-- statement:
--   The Exp Weight construction uses the mem shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExpWeight.lean#L69-L77
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExpWeight.lean#L69-L77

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
open Erdos274.ExpWeight
open scoped ENNReal
open Set
variable {ι : Type*} [Fintype ι]
variable {r : ι → ℝ≥0∞}
omit [Fintype ι]

theorem Erdos274.ExpWeight.mem_shift {e : ι → ℕ} {S : Set (ι → ℕ)} {z : ι → ℕ} :
    z ∈ shift e S ↔ e ≤ z ∧ z - e ∈ S := by sorry
