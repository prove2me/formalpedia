-- Prove2me | Theorems.hex_1f.hex_7f.Thm_Erdos274_PrimeOrder_ordMod_twentythree_seven
-- name    : Erdos274.PrimeOrder.ordMod_twentythree_seven
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:06.227925+00:00
-- url     : https://prove2.me/theorems/1f7fb464-a95c-54fb-b5a2-6ed8e17d09c0
-- title:
--   Prime Order: ord Mod twentythree seven
-- statement:
--   The Prime Order construction uses the ord Mod twentythree seven property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L563-L564
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L563-L564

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

theorem Erdos274.PrimeOrder.ordMod_twentythree_seven : ordMod 23 7 = 22 := by sorry
