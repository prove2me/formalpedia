-- Prove2me | Theorems.hex_40.hex_c5.Thm_Erdos274_PrimeOrder_primesBelow_eleven
-- name    : Erdos274.PrimeOrder.primesBelow_eleven
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:57:03.800462+00:00
-- url     : https://prove2.me/theorems/40c534e1-bec5-45bc-9b5a-64dd15665347
-- title:
--   Prime Order: primes Below eleven
-- statement:
--   The Prime Order construction uses the primes Below eleven property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L417-L417
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L417-L417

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

theorem Erdos274.PrimeOrder.primesBelow_eleven : Nat.primesBelow 11 = {2, 3, 5, 7} := by sorry
