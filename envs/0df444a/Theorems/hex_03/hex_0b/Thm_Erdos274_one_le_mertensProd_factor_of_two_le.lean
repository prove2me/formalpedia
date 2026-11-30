-- Prove2me | Theorems.hex_03.hex_0b.Thm_Erdos274_one_le_mertensProd_factor_of_two_le
-- name    : Erdos274.one_le_mertensProd_factor_of_two_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:00:52.447118+00:00
-- url     : https://prove2.me/theorems/030b23dd-9300-5780-ba1d-740b2251656d
-- title:
--   Erdos274: one le mertens Prod factor of two le
-- statement:
--   The Erdos274 construction uses the one le mertens Prod factor of two le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/Efficiency.lean#L53-L57
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/Efficiency.lean#L53-L57

module
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset

theorem Erdos274.one_le_mertensProd_factor_of_two_le {q : ℕ} (hq : 2 ≤ q) :
    1 ≤ (q : ℚ) / (q - 1) := by sorry
