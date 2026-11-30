-- Prove2me | Theorems.hex_11.hex_34.Thm_Scott1982_InfoSys_mem_listToLamDFinset
-- name    : Scott1982.InfoSys.mem_listToLamDFinset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:24:58.489233+00:00
-- url     : https://prove2.me/theorems/1134844d-dc53-5a63-be8f-51df1d1e2cb6
-- title:
--   Info Sys: mem list To Lam DFinset
-- statement:
--   The Info Sys construction uses the mem list To Lam DFinset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L2362-L2379
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L2362-L2379

import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_01.hex_00.Def_Scott1982_Sum
import Mathlib.Data.Finset.Card
import Definitions.hex_58.hex_89.Def_Scott1982_Factoid82
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α]
variable (A : InfoSys α)

theorem Scott1982.InfoSys.mem_listToLamDFinset {xs : List (RawLamToken α)}
    {h : ∀ t ∈ xs, IsLamWF A t} {p : LamDToken A} :
    p ∈ listToLamDFinset A xs h ↔ p.val ∈ xs := by sorry
