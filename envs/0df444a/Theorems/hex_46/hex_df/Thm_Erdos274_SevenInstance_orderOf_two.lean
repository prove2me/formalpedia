-- Prove2me | Theorems.hex_46.hex_df.Thm_Erdos274_SevenInstance_orderOf_two
-- name    : Erdos274.SevenInstance.orderOf_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:51:06.729627+00:00
-- url     : https://prove2.me/theorems/46dfb621-67b5-4297-ab8f-58a96c6dd445
-- title:
--   Seven Instance: order Of two
-- statement:
--   The multiplicative orders modulo `7` that fix the witness lengths.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/SevenInstance.lean#L47-L48
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/SevenInstance.lean#L47-L48

module
public import Definitions.hex_5a.hex_52.Def_Erdos274_KnownCases_Solvable_SevenClosure
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.NormNum.Prime
public import Definitions.hex_93.hex_97.Def_Erdos274_KnownCases_Solvable_SevenInstance
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.SevenInstance
open Set ExpWeight ApexCharging SevenClosure DivisorWeight
open scoped ENNReal NNReal

theorem Erdos274.SevenInstance.orderOf_two : orderOf (2 : ZMod 7) = 3 := by sorry
