-- Prove2me | Theorems.hex_42.hex_49.Thm_Erdos274_Step4Criterion_primesBelow_step
-- name    : Erdos274.Step4Criterion.primesBelow_step
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:01.875024+00:00
-- url     : https://prove2.me/theorems/4249b5f0-4c1d-4b4b-a456-3b914d967af3
-- title:
--   Step4 Criterion: primes Below step
-- statement:
--   The Step4 Criterion construction uses the primes Below step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Criterion.lean#L166-L176
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Criterion.lean#L166-L176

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

theorem Erdos274.Step4Criterion.primesBelow_step (M : ℕ) (hM : 1 ≤ M) :
    (6 * (M + 1) + 2).primesBelow ⊆ (6 * M + 2).primesBelow ∪ {6 * M + 5, 6 * M + 7} := by sorry
