-- Prove2me | Theorems.hex_0d.hex_f7.Thm_Scott1982_InfoSys_LamCon_singleton_bot
-- name    : Scott1982.InfoSys.LamCon_singleton_bot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:16:08.035144+00:00
-- url     : https://prove2.me/theorems/0df78e92-0b14-5d09-9eda-1ae63eb54b05
-- title:
--   Info Sys: Lam Con singleton bot
-- statement:
--   The Info Sys construction uses the Lam Con singleton bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L386-L399
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L386-L399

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

theorem Scott1982.InfoSys.LamCon_singleton_bot : LamCon A ({.bot} : Finset (RawLamToken α)) := by sorry
