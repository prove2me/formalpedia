-- Prove2me | Theorems.hex_12.hex_86.Thm_Scott1982_Constructive_mem_foldr_insert
-- name    : Scott1982.Constructive.mem_foldr_insert
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:08:20.031887+00:00
-- url     : https://prove2.me/theorems/1286ef36-ca47-56be-aa11-2206ffdfee39
-- title:
--   Constructive: mem foldr insert
-- statement:
--   The Constructive construction uses the mem foldr insert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Constructive.lean#L67-L77
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Constructive.lean#L67-L77

import Mathlib.Data.Finset.Basic
import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
set_option autoImplicit true
open Scott1982 Scott1982.Constructive
variable {α : Type*} [DecidableEq α]

theorem Scott1982.Constructive.mem_foldr_insert (a : α) (u : Finset α) (s : Multiset α) :
    a ∈ Multiset.foldr insert u s ↔ a ∈ u ∨ a ∈ s := by sorry
