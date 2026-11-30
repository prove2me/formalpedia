-- Prove2me | Theorems.hex_13.hex_0b.Thm_Scott1982_InfoSys_inf_mono
-- name    : Scott1982.InfoSys.inf_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:17:02.619259+00:00
-- url     : https://prove2.me/theorems/130b540a-4782-5fdd-a40d-94b3abea4d08
-- title:
--   Info Sys: inf mono
-- statement:
--   The Info Sys construction uses the inf mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid41.lean#L80-L82
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid41.lean#L80-L82

import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_65.hex_b5.Def_Scott1982_Factoid41
set_option autoImplicit true
open Scott1982
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.inf_mono {x₁ x₂ y₁ y₂ : sys.Element} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    sys.inf x₁ y₁ ≤ sys.inf x₂ y₂ := by sorry
