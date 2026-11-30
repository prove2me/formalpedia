-- Prove2me | Theorems.hex_29.hex_55.Thm_Scott1982_InfoSys_vUnfold_pairR
-- name    : Scott1982.InfoSys.vUnfold_pairR
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:10:57.993749+00:00
-- url     : https://prove2.me/theorems/29557227-6abb-5bd7-b00a-8cb3b068fc6f
-- title:
--   Info Sys: v Unfold pair R
-- statement:
--   The Info Sys construction uses the v Unfold pair R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid83.lean#L378-L379
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid83.lean#L378-L379

import Definitions.hex_dc.hex_ac.Def_Scott1982_Product
import Definitions.hex_56.hex_5d.Def_Scott1982_Factoid83
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false

theorem Scott1982.InfoSys.vUnfold_pairR (y : VToken) :
    vUnfold (.pairR y) = ⟨(.bot, y), Or.inl rfl⟩ := by sorry
