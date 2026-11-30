-- Prove2me | Theorems.hex_36.hex_ca.Thm_Scott1982_InfoSys_unitElement_eq_bot
-- name    : Scott1982.InfoSys.unitElement_eq_bot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:14:29.618551+00:00
-- url     : https://prove2.me/theorems/36ca2dd9-594a-52d7-ae12-2f3261c332ee
-- title:
--   Info Sys: unit Element eq bot
-- statement:
--   The unique element of `|1|` is `⊥`.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid65.lean#L51-L56
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid65.lean#L51-L56

import Definitions.hex_c2.hex_61.Def_Scott1982_Proposition56
import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_81.hex_d3.Def_Scott1982_Factoid65
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys

theorem Scott1982.InfoSys.unitElement_eq_bot (x : unitSystem.Element) : x = unitSystem.botElement := by sorry
