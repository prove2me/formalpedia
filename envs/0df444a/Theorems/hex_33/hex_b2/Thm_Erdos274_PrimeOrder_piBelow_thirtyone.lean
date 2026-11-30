-- Prove2me | Theorems.hex_33.hex_b2.Thm_Erdos274_PrimeOrder_piBelow_thirtyone
-- name    : Erdos274.PrimeOrder.piBelow_thirtyone
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:04:10.610084+00:00
-- url     : https://prove2.me/theorems/33b2cd54-64ff-5e35-96a7-f73211adc13b
-- title:
--   Prime Order: pi Below thirtyone
-- statement:
--   The Prime Order construction uses the pi Below thirtyone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L675-L677
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L675-L677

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

theorem Erdos274.PrimeOrder.piBelow_thirtyone : piBelow 31 = 2800733 / 442368 := by sorry
