-- Prove2me | Theorems.hex_48.hex_76.Thm_Scott1982_InfoSys_not_emptyEntails_singleton_tru
-- name    : Scott1982.InfoSys.not_emptyEntails_singleton_tru
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:21:43.386081+00:00
-- url     : https://prove2.me/theorems/48768bcc-c72d-42ad-be47-f1cbe8f2ce11
-- title:
--   Info Sys: not empty Entails singleton tru
-- statement:
--   The Info Sys construction uses the not empty Entails singleton tru property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid75.lean#L598-L600
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid75.lean#L598-L600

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

theorem Scott1982.InfoSys.not_emptyEntails_singleton_tru :
    ¬ EmptyEntails boolSystem ({BoolToken.tru} : Finset BoolToken) := by sorry
