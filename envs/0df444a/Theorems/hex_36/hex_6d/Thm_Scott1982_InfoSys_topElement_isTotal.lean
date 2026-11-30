-- Prove2me | Theorems.hex_36.hex_6d.Thm_Scott1982_InfoSys_topElement_isTotal
-- name    : Scott1982.InfoSys.topElement_isTotal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:08:42.958158+00:00
-- url     : https://prove2.me/theorems/366dc966-5c95-5fed-85d3-7256147324ca
-- title:
--   Info Sys: top Element is Total
-- statement:
--   The Info Sys construction uses the top Element is Total property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid34.lean#L40-L41
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid34.lean#L40-L41

import Definitions.hex_04.hex_bf.Def_Scott1982_InfoSys
import Definitions.hex_9f.hex_b8.Def_Scott1982_Factoid34
set_option autoImplicit true
open Scott1982
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.topElement_isTotal (h : sys.AllConsistent) :
    sys.IsTotal (sys.topElement h) := by sorry
