-- Prove2me | Theorems.hex_1d.hex_ee.Thm_Scott1982_InfoSys_compOp_toElement
-- name    : Scott1982.InfoSys.compOp_toElement
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:23:33.588888+00:00
-- url     : https://prove2.me/theorems/1dee3bc8-829e-599d-a88a-f3517d50b5ac
-- title:
--   Info Sys: comp Op to Element
-- statement:
--   The Info Sys construction uses the comp Op to Element property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid76.lean#L337-L357
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid76.lean#L337-L357

import Definitions.hex_44.hex_61.Def_Scott1982_Theorem72
import Definitions.hex_c2.hex_61.Def_Scott1982_Proposition56
import Definitions.hex_d0.hex_31.Def_Scott1982_Factoid76
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
open ApproximableMap
set_option linter.unusedSectionVars false
variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable (A : InfoSys α) (B : InfoSys β) (C : InfoSys γ)

theorem Scott1982.InfoSys.compOp_toElement (g : ApproximableMap B C) (f : ApproximableMap A B) :
    (compOp A B C).toElement
      (pairElements (functionSystem B C) (functionSystem A B)
        (approxMap_toElement B C g) (approxMap_toElement A B f)) =
      approxMap_toElement A C (comp g f) := by sorry
