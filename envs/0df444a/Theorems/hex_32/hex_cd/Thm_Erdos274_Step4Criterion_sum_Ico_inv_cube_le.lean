-- Prove2me | Theorems.hex_32.hex_cd.Thm_Erdos274_Step4Criterion_sum_Ico_inv_cube_le
-- name    : Erdos274.Step4Criterion.sum_Ico_inv_cube_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:14.242808+00:00
-- url     : https://prove2.me/theorems/32cd9ecf-f2e0-5b55-b75e-e0b9e734a8b6
-- title:
--   Step4 Criterion: sum Ico inv cube le
-- statement:
--   **`∑_{t < n ≤ t+K} n⁻³ ≤ 1/(2t²) − 1/(2(t+K)²)`**, by telescoping.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Criterion.lean#L301-L315
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Criterion.lean#L301-L315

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

theorem Erdos274.Step4Criterion.sum_Ico_inv_cube_le (t : ℕ) (ht : 1 ≤ t) (K : ℕ) :
    ∑ n ∈ Finset.Ico (t + 1) (t + 1 + K), ((n : ℚ) ^ 3)⁻¹ ≤
      1 / (2 * (t : ℚ) ^ 2) - 1 / (2 * ((t + K : ℕ) : ℚ) ^ 2) := by sorry
