-- Prove2me | Theorems.hex_14.hex_ab.Thm_Scott1982_InfoSys_mem_lamForgetFinset
-- name    : Scott1982.InfoSys.mem_lamForgetFinset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:13:19.749956+00:00
-- url     : https://prove2.me/theorems/14ab196c-223e-5b14-a2eb-b9db3d76cc91
-- title:
--   Info Sys: mem lam Forget Finset
-- statement:
--   The Info Sys construction uses the mem lam Forget Finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L485-L503
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L485-L503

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

theorem Scott1982.InfoSys.mem_lamForgetFinset {u : Finset (LamToken A)} {t : RawLamToken α} :
    t ∈ lamForgetFinset A u ↔ ∃ p ∈ u, p.val = t := by sorry
