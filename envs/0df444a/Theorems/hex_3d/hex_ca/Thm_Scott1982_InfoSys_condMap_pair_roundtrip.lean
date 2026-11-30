-- Prove2me | Theorems.hex_3d.hex_ca.Thm_Scott1982_InfoSys_condMap_pair_roundtrip
-- name    : Scott1982.InfoSys.condMap_pair_roundtrip
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:22:54.217047+00:00
-- url     : https://prove2.me/theorems/3dcaa5bd-f0e8-5c95-9235-7e67a2eed2ff
-- title:
--   Info Sys: cond Map pair roundtrip
-- statement:
--   One direction of the conditional isomorphism on pairs.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid75.lean#L670-L673
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid75.lean#L670-L673

import Mathlib.Data.Multiset.MapFold
import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_44.hex_61.Def_Scott1982_Theorem72
import Definitions.hex_d2.hex_aa.Def_Scott1982_Factoid25
import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35
import Definitions.hex_7f.hex_52.Def_Scott1982_Factoid75
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable (A : InfoSys α) (B : InfoSys β)
open ApproximableMap

theorem Scott1982.InfoSys.condMap_pair_roundtrip (x y : A.Element) :
    (condMap A x y).toElement boolTrue = x ∧
    (condMap A x y).toElement boolFalse = y := by sorry
