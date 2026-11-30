-- Prove2me | Theorems.hex_37.hex_0d.Thm_DilworthTheorem_isAntichain_singleton
-- name    : DilworthTheorem.isAntichain_singleton
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T09:49:09.461879+00:00
-- url     : https://prove2.me/theorems/370d7b85-671d-42c7-ac8f-395ebfff8ea8
-- title:
--   Dilworth Theorem: is Antichain singleton
-- statement:
--   The Dilworth Theorem construction uses the is Antichain singleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/insammael/stable-marriage-f6/blob/2bbce71bd8dedafd31539ed6a7a5cd71b12f50d6/StableMarriageF6/DilworthTheorem.lean#L53-L54
-- source:
--   https://github.com/insammael/stable-marriage-f6/blob/2bbce71bd8dedafd31539ed6a7a5cd71b12f50d6/StableMarriageF6/DilworthTheorem.lean#L53-L54

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Antichain
import Mathlib.Tactic
import Definitions.hex_67.hex_e5.Def_StableMarriageF6_DilworthTheorem
set_option autoImplicit true
open DilworthTheorem
open Finset
open Classical
variable {α : Type*} [PartialOrder α]

theorem DilworthTheorem.isAntichain_singleton (x : α) : IsAntichain ({x} : Set α) := by sorry
