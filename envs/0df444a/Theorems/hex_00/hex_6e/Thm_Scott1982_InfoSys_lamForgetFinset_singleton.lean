-- Prove2me | Theorems.hex_00.hex_6e.Thm_Scott1982_InfoSys_lamForgetFinset_singleton
-- name    : Scott1982.InfoSys.lamForgetFinset_singleton
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:16:13.372541+00:00
-- url     : https://prove2.me/theorems/006eee7e-b6e6-5814-80a5-1c6a8d324c33
-- title:
--   Info Sys: lam Forget Finset singleton
-- statement:
--   The Info Sys construction uses the lam Forget Finset singleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L508-L518
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L508-L518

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

theorem Scott1982.InfoSys.lamForgetFinset_singleton (p : LamToken A) :
    lamForgetFinset A {p} = {p.val} := by sorry
