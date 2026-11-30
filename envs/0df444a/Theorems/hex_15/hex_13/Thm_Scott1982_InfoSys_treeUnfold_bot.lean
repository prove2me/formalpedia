-- Prove2me | Theorems.hex_15.hex_13.Thm_Scott1982_InfoSys_treeUnfold_bot
-- name    : Scott1982.InfoSys.treeUnfold_bot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:10:34.256136+00:00
-- url     : https://prove2.me/theorems/1513cff5-7204-5bfe-84f1-fd0c9df41570
-- title:
--   Info Sys: tree Unfold bot
-- statement:
--   The Info Sys construction uses the tree Unfold bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid81.lean#L658-L658
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid81.lean#L658-L658

import Definitions.hex_dc.hex_ac.Def_Scott1982_Product
import Definitions.hex_01.hex_00.Def_Scott1982_Sum
import Definitions.hex_1a.hex_f0.Def_Scott1982_Factoid81
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α]
variable (A : InfoSys α)

theorem Scott1982.InfoSys.treeUnfold_bot : treeUnfold A treeBot = SumToken.bot := by sorry
