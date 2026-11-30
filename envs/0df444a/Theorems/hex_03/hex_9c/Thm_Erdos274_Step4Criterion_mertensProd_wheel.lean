-- Prove2me | Theorems.hex_03.hex_9c.Thm_Erdos274_Step4Criterion_mertensProd_wheel
-- name    : Erdos274.Step4Criterion.mertensProd_wheel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:07.403433+00:00
-- url     : https://prove2.me/theorems/039c6552-fe0b-4003-aa14-d0a3168e9f6e
-- title:
--   Step4 Criterion: mertens Prod wheel
-- statement:
--   **`Π³ ≤ Π₈³·(12M+5)/17` over the primes below `6M + 2`**: the pair
--   factors telescope from `M = 1`, where the bound is an equality.  The constant
--   is `Π₈ = piBelow 8` itself, not a chosen number.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Criterion.lean#L199-L269
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Criterion.lean#L199-L269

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

theorem Erdos274.Step4Criterion.mertensProd_wheel (M : ℕ) (hM : 1 ≤ M) :
    mertensProd (6 * M + 2).primesBelow ^ 3 ≤ piBelow 8 ^ 3 * (12 * M + 5) / 17 := by sorry
