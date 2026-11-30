-- Prove2me | Theorems.hex_33.hex_e6.Thm_Erdos274_ExpWeight_W_univ
-- name    : Erdos274.ExpWeight.W_univ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:05:18.416153+00:00
-- url     : https://prove2.me/theorems/33e61022-3085-46bd-b89f-5970eab98bc0
-- title:
--   Exp Weight: W univ
-- statement:
--   **`W(ℕ^ι) = ∏ᵢ (1 − rᵢ)⁻¹`.**  With `rᵢ = 1/qᵢ` this is `∏ qᵢ/(qᵢ − 1)`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExpWeight.lean#L173-L175
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExpWeight.lean#L173-L175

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

theorem Erdos274.ExpWeight.W_univ (r : ι → ℝ≥0∞) : W r univ = ∏ i, (1 - r i)⁻¹ := by sorry
