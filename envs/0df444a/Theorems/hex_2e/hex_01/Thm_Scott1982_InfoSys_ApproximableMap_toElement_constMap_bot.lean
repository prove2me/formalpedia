-- Prove2me | Theorems.hex_2e.hex_01.Thm_Scott1982_InfoSys_ApproximableMap_toElement_constMap_bot
-- name    : Scott1982.InfoSys.ApproximableMap.toElement_constMap_bot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:18:50.578135+00:00
-- url     : https://prove2.me/theorems/2e0139da-41e4-5238-9e73-8a1455e2e068
-- title:
--   Approximable Map: to Element const Map bot
-- statement:
--   Elements of `|A|` are in bijection with approximable maps `1 → A` via `const`.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid65.lean#L74-L76
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid65.lean#L74-L76

import Definitions.hex_c2.hex_61.Def_Scott1982_Proposition56
import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_81.hex_d3.Def_Scott1982_Factoid65
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
open Scott1982.InfoSys.ApproximableMap
variable {α : Type*} [DecidableEq α] {A : InfoSys α}

theorem Scott1982.InfoSys.ApproximableMap.toElement_constMap_bot (b : A.Element) :
    (constMap (A := unitSystem) b).toElement unitSystem.botElement = b := by sorry
