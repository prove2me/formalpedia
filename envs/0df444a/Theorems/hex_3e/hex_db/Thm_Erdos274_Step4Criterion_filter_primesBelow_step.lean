-- Prove2me | Theorems.hex_3e.hex_db.Thm_Erdos274_Step4Criterion_filter_primesBelow_step
-- name    : Erdos274.Step4Criterion.filter_primesBelow_step
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:12:58.651503+00:00
-- url     : https://prove2.me/theorems/3edb1bdc-a5b5-43e8-a6a6-63fc1256f347
-- title:
--   Step4 Criterion: filter primes Below step
-- statement:
--   The primes in a block of six above `5` are `6M+5` and `6M+7`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Criterion.lean#L145-L164
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Criterion.lean#L145-L164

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

theorem Erdos274.Step4Criterion.filter_primesBelow_step (M c : ℕ) (hc : 5 ≤ c) :
    ((6 * (M + 1) + 2).primesBelow.filter (c ≤ ·)) ⊆
      ((6 * M + 2).primesBelow.filter (c ≤ ·)) ∪ {6 * M + 5, 6 * M + 7} := by sorry
