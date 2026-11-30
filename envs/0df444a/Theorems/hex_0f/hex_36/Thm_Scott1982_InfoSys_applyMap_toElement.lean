-- Prove2me | Theorems.hex_0f.hex_36.Thm_Scott1982_InfoSys_applyMap_toElement
-- name    : Scott1982.InfoSys.applyMap_toElement
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:20:06.453152+00:00
-- url     : https://prove2.me/theorems/0f3648fc-4079-5af0-8ebb-797bf7a0b04c
-- title:
--   Info Sys: apply Map to Element
-- statement:
--   **Theorem 7.2.** `apply(g, y) = g(y)`.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Theorem72.lean#L689-L762
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Theorem72.lean#L689-L762

import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_ca.hex_47.Def_Scott1982_Proposition53
import Definitions.hex_89.hex_21.Def_Scott1982_Proposition55
import Definitions.hex_f5.hex_99.Def_Scott1982_Proposition62
import Definitions.hex_cc.hex_3b.Def_Scott1982_Factoid32
import Definitions.hex_44.hex_61.Def_Scott1982_Theorem72
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable (A : InfoSys α) (B : InfoSys β) (C : InfoSys γ)
open ApproximableMap

theorem Scott1982.InfoSys.applyMap_toElement (g : (functionSystem B C).Element) (y : B.Element) :
    (applyMap (B := B) (C := C)).toElement
      (pairElements (functionSystem B C) B g y) =
      (element_toApproxMap B C g).toElement y := by sorry
