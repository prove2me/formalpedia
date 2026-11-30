-- Prove2me | Theorems.hex_1f.hex_f3.Thm_Scott1982_InfoSys_ApproximableMap_strictify_toElement_le
-- name    : Scott1982.InfoSys.ApproximableMap.strictify_toElement_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:22:29.001532+00:00
-- url     : https://prove2.me/theorems/1ff3656e-6ae1-5069-a7e4-e212d0daba75
-- title:
--   Approximable Map: strictify to Element le
-- statement:
--   The Approximable Map construction uses the strictify to Element le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid75.lean#L123-L129
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid75.lean#L123-L129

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
open Scott1982.InfoSys.ApproximableMap

theorem Scott1982.InfoSys.ApproximableMap.strictify_toElement_le (f : ApproximableMap A B) (x : A.Element) :
    (strictify A B f).toElement x ≤ f.toElement x := by sorry
