-- Prove2me | Theorems.hex_05.hex_5a.Thm_Hollom_card_chainBetween
-- name    : Hollom.card_chainBetween
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T10:09:18.074631+00:00
-- url     : https://prove2.me/theorems/055ac535-62a0-4cc6-8296-1f6bd2171939
-- title:
--   Hollom: card chain Between
-- statement:
--   The Hollom construction uses the card chain Between property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/b-mehta/AharoniKorman/blob/ea16ed47faa49d6d815c8fb397b02e71b231781b/AharoniKorman/Counterexample.lean#L605-L613
-- source:
--   https://github.com/b-mehta/AharoniKorman/blob/ea16ed47faa49d6d815c8fb397b02e71b231781b/AharoniKorman/Counterexample.lean#L605-L613

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Setoid.Partition
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.CompleteLattice
import Mathlib.Order.Interval.Set.Infinite
import Definitions.hex_98.hex_51.Def_AharoniKorman_ForMathlib_Misc
import Definitions.hex_2c.hex_e7.Def_AharoniKorman_Counterexample
set_option autoImplicit true
attribute [local aesop 2 simp] Set.subset_def Finset.subset_iff
open Hollom
local notation3 "h(" x ", " y ", " z ")" => toHollom (x, y, z)
variable {C : Set Hollom}
open Filter
variable {f : SpinalMap C}
open Finset
open Finset

theorem Hollom.card_chainBetween {a b c d : ℕ} (hac : a ≤ c) (hbd : b ≤ d) :
    #(chainBetween a b c d) = c + d + 1 - (a + b) := by sorry
