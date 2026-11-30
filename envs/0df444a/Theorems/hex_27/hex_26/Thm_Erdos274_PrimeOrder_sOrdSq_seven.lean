-- Prove2me | Theorems.hex_27.hex_26.Thm_Erdos274_PrimeOrder_sOrdSq_seven
-- name    : Erdos274.PrimeOrder.sOrdSq_seven
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:01:33.041146+00:00
-- url     : https://prove2.me/theorems/2726fb1a-b411-4d3f-936f-b61ab55ef574
-- title:
--   Prime Order: s Ord Sq seven
-- statement:
--   `S₇⁽²⁾ = 1/64 + 1/531441 + 1/244140625`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L404-L406
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L404-L406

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

theorem Erdos274.PrimeOrder.sOrdSq_seven : sOrdSq 7 = 1 / 64 + 1 / 531441 + 1 / 244140625 := by sorry
