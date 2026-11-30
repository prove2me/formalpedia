-- Prove2me | Theorems.hex_2c.hex_d4.Thm_Erdos274_Step4Criterion_exists_cube_bracket
-- name    : Erdos274.Step4Criterion.exists_cube_bracket
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:09.720475+00:00
-- url     : https://prove2.me/theorems/2cd47fba-69ff-5ebc-824c-e2b78a88ef90
-- title:
--   Step4 Criterion: exists cube bracket
-- statement:
--   Every `p` lies in a cube bracket `t³ ≤ p < (t+1)³`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Criterion.lean#L280-L290
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Criterion.lean#L280-L290

module
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Mathlib.Tactic.NormNum.Prime
public import Definitions.hex_a0.hex_50.Def_Erdos274_KnownCases_Solvable_Step4Criterion
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Step4Criterion
open Finset PrimeOrder

theorem Erdos274.Step4Criterion.exists_cube_bracket (p : ℕ) : ∃ t, t ^ 3 ≤ p ∧ p < (t + 1) ^ 3 := by sorry
