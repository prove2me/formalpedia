-- Prove2me | Theorems.hex_21.hex_6c.Thm_Scott1982_InfoSys_LamEnt_bot
-- name    : Scott1982.InfoSys.LamEnt_bot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:16:23.400322+00:00
-- url     : https://prove2.me/theorems/216c6ea1-23bb-540f-93a0-31c6b91c93f9
-- title:
--   Info Sys: Lam Ent bot
-- statement:
--   The Info Sys construction uses the Lam Ent bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L666-L671
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L666-L671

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

theorem Scott1982.InfoSys.LamEnt_bot {u : Finset (RawLamToken α)} (hu : LamCon A u) :
    LamEnt A u .bot := by sorry
