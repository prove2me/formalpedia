-- Prove2me | Theorems.hex_0f.hex_53.Thm_Erdos274_PrimeOrder_piBelow_twentynine_le
-- name    : Erdos274.PrimeOrder.piBelow_twentynine_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:42.231811+00:00
-- url     : https://prove2.me/theorems/0f536837-5dbc-5c79-8310-6c62f6ff7dfe
-- title:
--   Prime Order: pi Below twentynine le
-- statement:
--   The Prime Order construction uses the pi Below twentynine le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L628-L629
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L628-L629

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

theorem Erdos274.PrimeOrder.piBelow_twentynine_le : piBelow 29 ≤ 31 / 5 := by sorry
