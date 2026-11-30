-- Prove2me | Theorems.hex_1e.hex_bb.Thm_Erdos274_PrimeOrder_ordMod_twentythree_two
-- name    : Erdos274.PrimeOrder.ordMod_twentythree_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:00.389459+00:00
-- url     : https://prove2.me/theorems/1ebb9986-7bf8-464c-9265-161df6908153
-- title:
--   Prime Order: ord Mod twentythree two
-- statement:
--   The Prime Order construction uses the ord Mod twentythree two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L554-L555
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L554-L555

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

theorem Erdos274.PrimeOrder.ordMod_twentythree_two : ordMod 23 2 = 11 := by sorry
