-- Prove2me | Theorems.hex_1a.hex_ec.Thm_Scott1982_InfoSys_familyInf_le_iff
-- name    : Scott1982.InfoSys.familyInf_le_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:17:11.939645+00:00
-- url     : https://prove2.me/theorems/1aec636b-182b-52d1-8a7c-35ddf41b98d9
-- title:
--   Info Sys: family Inf le iff
-- statement:
--   `familyInf` is the greatest lower bound of the family.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid42.lean#L50-L52
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid42.lean#L50-L52

import Definitions.hex_65.hex_b5.Def_Scott1982_Factoid41
import Definitions.hex_0e.hex_6f.Def_Scott1982_Factoid42
set_option autoImplicit true
open Scott1982
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.familyInf_le_iff (S : Set sys.Element) (hne : S.Nonempty) {z : sys.Element} :
    z ≤ sys.familyInf S hne ↔ ∀ x ∈ S, z ≤ x := by sorry
