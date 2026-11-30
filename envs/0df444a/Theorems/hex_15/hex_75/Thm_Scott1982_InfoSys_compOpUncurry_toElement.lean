-- Prove2me | Theorems.hex_15.hex_75.Thm_Scott1982_InfoSys_compOpUncurry_toElement
-- name    : Scott1982.InfoSys.compOpUncurry_toElement
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:22:13.121253+00:00
-- url     : https://prove2.me/theorems/15754868-35d2-4a14-b5d0-c07bc6a0c981
-- title:
--   Info Sys: comp Op Uncurry to Element
-- statement:
--   The Info Sys construction uses the comp Op Uncurry to Element property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid76.lean#L254-L335
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid76.lean#L254-L335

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

theorem Scott1982.InfoSys.compOpUncurry_toElement (g : ApproximableMap B C) (f : ApproximableMap A B)
    (x : A.Element) :
    (compOpUncurry A B C).toElement
      (pairElements (productSystem (functionSystem B C) (functionSystem A B)) A
        (pairElements (functionSystem B C) (functionSystem A B)
          (approxMap_toElement B C g) (approxMap_toElement A B f))
        x) =
      (comp g f).toElement x := by sorry
