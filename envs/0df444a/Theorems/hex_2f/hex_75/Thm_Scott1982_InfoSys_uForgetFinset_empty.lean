-- Prove2me | Theorems.hex_2f.hex_75.Thm_Scott1982_InfoSys_uForgetFinset_empty
-- name    : Scott1982.InfoSys.uForgetFinset_empty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:10:26.253176+00:00
-- url     : https://prove2.me/theorems/2f75780d-7a90-40e8-9708-40a20687e27e
-- title:
--   Info Sys: u Forget Finset empty
-- statement:
--   The Info Sys construction uses the u Forget Finset empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid83.lean#L435-L435
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid83.lean#L435-L435

import Definitions.hex_dc.hex_ac.Def_Scott1982_Product
import Definitions.hex_56.hex_5d.Def_Scott1982_Factoid83
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false

theorem Scott1982.InfoSys.uForgetFinset_empty : uForgetFinset (∅ : Finset UToken) = ∅ := by sorry
