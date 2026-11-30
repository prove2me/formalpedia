-- Prove2me | Theorems.hex_0e.hex_fd.Thm_Erdos274_PrimeOrder_ordMod_twentythree_eleven
-- name    : Erdos274.PrimeOrder.ordMod_twentythree_eleven
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:08.930497+00:00
-- url     : https://prove2.me/theorems/0efd358f-b2f7-523f-9d50-dfe23d9eaf72
-- title:
--   Prime Order: ord Mod twentythree eleven
-- statement:
--   The Prime Order construction uses the ord Mod twentythree eleven property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L566-L567
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L566-L567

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

theorem Erdos274.PrimeOrder.ordMod_twentythree_eleven : ordMod 23 11 = 22 := by sorry
