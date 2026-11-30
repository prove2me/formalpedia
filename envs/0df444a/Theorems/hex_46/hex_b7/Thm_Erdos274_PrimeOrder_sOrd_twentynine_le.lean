-- Prove2me | Theorems.hex_46.hex_b7.Thm_Erdos274_PrimeOrder_sOrd_twentynine_le
-- name    : Erdos274.PrimeOrder.sOrd_twentynine_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:42.572478+00:00
-- url     : https://prove2.me/theorems/46b7f1ef-7b25-56f0-a5ee-52eb559919f6
-- title:
--   Prime Order: s Ord twentynine le
-- statement:
--   `S₂₉ < 1/70000`, the constant of `cePrime_twentynine`.  `ord₂₉ 17 = 4` is
--   the smallest order in the range and supplies most of the mass.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L633-L638
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L633-L638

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

theorem Erdos274.PrimeOrder.sOrd_twentynine_le : sOrd 29 ≤ 1 / 70000 := by sorry
