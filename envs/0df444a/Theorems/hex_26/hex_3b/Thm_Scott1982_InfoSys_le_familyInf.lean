-- Prove2me | Theorems.hex_26.hex_3b.Thm_Scott1982_InfoSys_le_familyInf
-- name    : Scott1982.InfoSys.le_familyInf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:14:09.788928+00:00
-- url     : https://prove2.me/theorems/263ba39e-1dd5-5f9a-9ba7-fbb603ab2e75
-- title:
--   Info Sys: le family Inf
-- statement:
--   The Info Sys construction uses the le family Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid42.lean#L45-L47
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid42.lean#L45-L47

import Definitions.hex_65.hex_b5.Def_Scott1982_Factoid41
import Definitions.hex_0e.hex_6f.Def_Scott1982_Factoid42
set_option autoImplicit true
open Scott1982
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.le_familyInf (S : Set sys.Element) (hne : S.Nonempty) {z : sys.Element}
    (h : ∀ x ∈ S, z ≤ x) : z ≤ sys.familyInf S hne := by sorry
