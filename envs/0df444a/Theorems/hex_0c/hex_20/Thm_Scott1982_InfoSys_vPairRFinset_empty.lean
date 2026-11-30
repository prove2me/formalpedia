-- Prove2me | Theorems.hex_0c.hex_20.Thm_Scott1982_InfoSys_vPairRFinset_empty
-- name    : Scott1982.InfoSys.vPairRFinset_empty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:10:42.019528+00:00
-- url     : https://prove2.me/theorems/0c20e187-674b-5eba-b33d-5c3149310478
-- title:
--   Info Sys: v Pair RFinset empty
-- statement:
--   The Info Sys construction uses the v Pair RFinset empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid83.lean#L138-L138
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid83.lean#L138-L138

import Definitions.hex_dc.hex_ac.Def_Scott1982_Product
import Definitions.hex_56.hex_5d.Def_Scott1982_Factoid83
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false

theorem Scott1982.InfoSys.vPairRFinset_empty : vPairRFinset (∅ : Finset VToken) = ∅ := by sorry
