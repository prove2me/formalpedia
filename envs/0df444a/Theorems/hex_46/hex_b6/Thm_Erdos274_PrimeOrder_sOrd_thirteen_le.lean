-- Prove2me | Theorems.hex_46.hex_b6.Thm_Erdos274_PrimeOrder_sOrd_thirteen_le
-- name    : Erdos274.PrimeOrder.sOrd_thirteen_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:02:21.080882+00:00
-- url     : https://prove2.me/theorems/46b64e9b-f6ea-4402-97fc-e4bf98d2f0d4
-- title:
--   Prime Order: s Ord thirteen le
-- statement:
--   `S₁₃ < 389/10000`, the constant of `cePrime_thirteen`.  This is the prime
--   where the uncoupled criterion (CE) fails, so the margin matters.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L466-L469
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L466-L469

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

theorem Erdos274.PrimeOrder.sOrd_thirteen_le : sOrd 13 ≤ 389 / 10000 := by sorry
