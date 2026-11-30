-- Prove2me | Theorems.hex_1b.hex_5f.Thm_Erdos274_PrimeOrder_primesBelow_twentythree
-- name    : Erdos274.PrimeOrder.primesBelow_twentythree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:57:21.535047+00:00
-- url     : https://prove2.me/theorems/1b5f33a7-d603-4ae1-bc1b-5310a97f797c
-- title:
--   Prime Order: primes Below twentythree
-- statement:
--   The Prime Order construction uses the primes Below twentythree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L551-L552
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L551-L552

module
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.Finite.Basic
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.PrimeOrder
open Finset

theorem Erdos274.PrimeOrder.primesBelow_twentythree :
    Nat.primesBelow 23 = {2, 3, 5, 7, 11, 13, 17, 19} := by sorry
