-- Prove2me | Theorems.hex_03.hex_09.Thm_Erdos274_PrimeOrder_ordMod_thirteen_two
-- name    : Erdos274.PrimeOrder.ordMod_thirteen_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:01:55.367478+00:00
-- url     : https://prove2.me/theorems/03092c98-d0e3-4653-91c2-ff5987aa44bd
-- title:
--   Prime Order: ord Mod thirteen two
-- statement:
--   The Prime Order construction uses the ord Mod thirteen two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L445-L446
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L445-L446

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

theorem Erdos274.PrimeOrder.ordMod_thirteen_two : ordMod 13 2 = 12 := by sorry
