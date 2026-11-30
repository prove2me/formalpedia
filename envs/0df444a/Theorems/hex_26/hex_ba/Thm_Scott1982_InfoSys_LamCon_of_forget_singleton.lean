-- Prove2me | Theorems.hex_26.hex_ba.Thm_Scott1982_InfoSys_LamCon_of_forget_singleton
-- name    : Scott1982.InfoSys.LamCon_of_forget_singleton
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:16:30.783415+00:00
-- url     : https://prove2.me/theorems/26baa9b0-9d06-45fa-a588-a06e419facbf
-- title:
--   Info Sys: Lam Con of forget singleton
-- statement:
--   The Info Sys construction uses the Lam Con of forget singleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L605-L611
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L605-L611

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

theorem Scott1982.InfoSys.LamCon_of_forget_singleton (p : LamToken A) :
    LamCon A (lamForgetFinset A {p}) := by sorry
