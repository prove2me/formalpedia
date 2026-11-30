-- Prove2me | Theorems.hex_32.hex_73.Thm_Erdos274_PrimeOrder_ordMod_thirteen_five
-- name    : Erdos274.PrimeOrder.ordMod_thirteen_five
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:02:03.585862+00:00
-- url     : https://prove2.me/theorems/32736307-7b19-46e3-8ab2-66c31968d5a9
-- title:
--   Prime Order: ord Mod thirteen five
-- statement:
--   The Prime Order construction uses the ord Mod thirteen five property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L451-L452
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L451-L452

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

theorem Erdos274.PrimeOrder.ordMod_thirteen_five : ordMod 13 5 = 4 := by sorry
