-- Prove2me | Theorems.hex_3b.hex_5d.Thm_Scott1982_InfoSys_LamConN_insert_bot
-- name    : Scott1982.InfoSys.LamConN_insert_bot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:16:44.215377+00:00
-- url     : https://prove2.me/theorems/3b5d4034-1acd-5e3b-abc0-1a4468e09693
-- title:
--   Info Sys: Lam Con N insert bot
-- statement:
--   The Info Sys construction uses the Lam Con N insert bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L941-L953
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L941-L953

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

theorem Scott1982.InfoSys.LamConN_insert_bot {n : ℕ} {u : Finset (RawLamToken α)}
    (hu : LamConN A n u) : LamConN A n (insert (.bot : RawLamToken α) u) := by sorry
