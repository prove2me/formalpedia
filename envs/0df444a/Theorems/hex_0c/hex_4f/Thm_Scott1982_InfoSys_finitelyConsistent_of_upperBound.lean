-- Prove2me | Theorems.hex_0c.hex_4f.Thm_Scott1982_InfoSys_finitelyConsistent_of_upperBound
-- name    : Scott1982.InfoSys.finitelyConsistent_of_upperBound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:15:02.624135+00:00
-- url     : https://prove2.me/theorems/0c4fcf15-5491-5328-b7cc-06d11417b114
-- title:
--   Info Sys: finitely Consistent of upper Bound
-- statement:
--   An upper bound of `S` forces the carrier-union to be finitely consistent.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid43.lean#L124-L131
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid43.lean#L124-L131

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35
import Definitions.hex_0e.hex_6f.Def_Scott1982_Factoid42
import Definitions.hex_35.hex_1c.Def_Scott1982_Factoid43
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.finitelyConsistent_of_upperBound (S : Set sys.Element) {z : sys.Element}
    (h : ∀ x ∈ S, x ≤ z) : sys.IsFinitelyConsistent (sys.familyUnionCarrier S) := by sorry
