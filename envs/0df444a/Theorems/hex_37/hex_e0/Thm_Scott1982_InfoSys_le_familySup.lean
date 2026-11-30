-- Prove2me | Theorems.hex_37.hex_e0.Thm_Scott1982_InfoSys_le_familySup
-- name    : Scott1982.InfoSys.le_familySup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:14:13.797474+00:00
-- url     : https://prove2.me/theorems/37e08a0e-76b8-5e83-b5c9-86f6548086e6
-- title:
--   Info Sys: le family Sup
-- statement:
--   The Info Sys construction uses the le family Sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid43.lean#L106-L110
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid43.lean#L106-L110

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35
import Definitions.hex_0e.hex_6f.Def_Scott1982_Factoid42
import Definitions.hex_35.hex_1c.Def_Scott1982_Factoid43
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.le_familySup (S : Set sys.Element)
    (hU : sys.IsFinitelyConsistent (sys.familyUnionCarrier S)) {x : sys.Element}
    (hx : x ∈ S) : x ≤ sys.familySup S hU := by sorry
