-- Prove2me | Theorems.hex_43.hex_66.Thm_Erdos274_PrimeOrder_piBelow_seventeen
-- name    : Erdos274.PrimeOrder.piBelow_seventeen
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:02:26.202598+00:00
-- url     : https://prove2.me/theorems/43663585-1d91-4927-a6fb-c68d3a163290
-- title:
--   Prime Order: pi Below seventeen
-- statement:
--   The Prime Order construction uses the pi Below seventeen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L496-L498
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L496-L498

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

theorem Erdos274.PrimeOrder.piBelow_seventeen : piBelow 17 = 1001 / 192 := by sorry
