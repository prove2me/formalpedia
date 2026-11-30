-- Prove2me | Theorems.hex_02.hex_5e.Thm_Scott1982_InfoSys_LamEntN_con
-- name    : Scott1982.InfoSys.LamEntN_con
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:14:50.14955+00:00
-- url     : https://prove2.me/theorems/025e059b-07f5-4e3e-a031-499e4cd4efaf
-- title:
--   Info Sys: Lam Ent N con
-- statement:
--   The Info Sys construction uses the Lam Ent N con property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L673-L685
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L673-L685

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

theorem Scott1982.InfoSys.LamEntN_con {n : ℕ} {u : Finset (RawLamToken α)} {t : RawLamToken α}
    (ht : LamEntN A n u t) : LamConN A n u := by sorry
