-- Prove2me | Theorems.hex_1b.hex_38.Thm_Erdos274_ExpWeight_W_shift
-- name    : Erdos274.ExpWeight.W_shift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:01:13.905899+00:00
-- url     : https://prove2.me/theorems/1b3850b6-740f-55e8-82de-756ddb00572f
-- title:
--   Exp Weight: W shift
-- statement:
--   **`W(S + e) = w(e)·W(S)`.**  Translation by `e` is injective and multiplies
--   every weight by `w(e)`; there is no boundary to lose mass at.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExpWeight.lean#L117-L127
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExpWeight.lean#L117-L127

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

theorem Erdos274.ExpWeight.W_shift (e : ι → ℕ) (S : Set (ι → ℕ)) : W r (shift e S) = w r e * W r S := by sorry
