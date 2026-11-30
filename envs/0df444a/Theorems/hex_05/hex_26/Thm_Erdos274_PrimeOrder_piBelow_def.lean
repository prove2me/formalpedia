-- Prove2me | Theorems.hex_05.hex_26.Thm_Erdos274_PrimeOrder_piBelow_def
-- name    : Erdos274.PrimeOrder.piBelow_def
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:55:43.073446+00:00
-- url     : https://prove2.me/theorems/05266e39-f179-4349-85af-f6fb142d58ab
-- title:
--   Prime Order: pi Below def
-- statement:
--   The Prime Order construction uses the pi Below def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L70-L70
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L70-L70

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

theorem Erdos274.PrimeOrder.piBelow_def (p : ℕ) : piBelow p = mertensProd p.primesBelow := by sorry
