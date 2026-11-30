-- Prove2me | Theorems.hex_0b.hex_b2.Thm_Scott1982_InfoSys_ApproximableMap_approxMap_from_unit_eq_const
-- name    : Scott1982.InfoSys.ApproximableMap.approxMap_from_unit_eq_const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:18:45.149152+00:00
-- url     : https://prove2.me/theorems/0bb28f89-f3d4-589d-a4e6-bfd8a1b980db
-- title:
--   Approximable Map: approx Map from unit eq const
-- statement:
--   Every approximable map out of `1` is constant (Scott Factoid 6.5).
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid65.lean#L63-L66
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid65.lean#L63-L66

import Definitions.hex_c2.hex_61.Def_Scott1982_Proposition56
import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_81.hex_d3.Def_Scott1982_Factoid65
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
open Scott1982.InfoSys.ApproximableMap
variable {α : Type*} [DecidableEq α] {A : InfoSys α}

theorem Scott1982.InfoSys.ApproximableMap.approxMap_from_unit_eq_const (f : ApproximableMap unitSystem A) :
    f = constMap (A := unitSystem) (f.toElement unitSystem.botElement) := by sorry
