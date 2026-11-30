-- Prove2me | Theorems.hex_39.hex_e6.Thm_Scott1982_InfoSys_ApproximableMap_fixElement_le_of_pre_fixed
-- name    : Scott1982.InfoSys.ApproximableMap.fixElement_le_of_pre_fixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:20:22.157141+00:00
-- url     : https://prove2.me/theorems/39e6e9e1-012a-5c41-9955-d6796ad699e4
-- title:
--   Approximable Map: fix Element le of pre fixed
-- statement:
--   **Theorem 7.3(iii).** `fix(f)` is below every pre-fixed point.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Fixpoint.lean#L249-L255
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Fixpoint.lean#L249-L255

import Definitions.hex_44.hex_61.Def_Scott1982_Theorem72
import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_bb.hex_d1.Def_Scott1982_Fixpoint
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α] (A : InfoSys α)
open Scott1982.InfoSys.ApproximableMap

theorem Scott1982.InfoSys.ApproximableMap.fixElement_le_of_pre_fixed (f : ApproximableMap A A) (x : A.Element)
    (hpre : f.toElement x ≤ x) : fixElement A f ≤ x := by sorry
