-- Prove2me | Theorems.hex_1e.hex_87.Thm_Erdos274_PrimeOrder_ordMod_twentynine_twentythree
-- name    : Erdos274.PrimeOrder.ordMod_twentynine_twentythree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:40.978997+00:00
-- url     : https://prove2.me/theorems/1e87d417-5464-4125-8b0c-449b8fb7d72e
-- title:
--   Prime Order: ord Mod twentynine twentythree
-- statement:
--   The Prime Order construction uses the ord Mod twentynine twentythree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L621-L622
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L621-L622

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

theorem Erdos274.PrimeOrder.ordMod_twentynine_twentythree : ordMod 29 23 = 7 := by sorry
