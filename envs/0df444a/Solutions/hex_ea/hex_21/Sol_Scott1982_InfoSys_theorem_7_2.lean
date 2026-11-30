-- Prove2me | solution 1 for Scott1982.InfoSys.theorem_7_2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:27:01.65616+00:00
-- url     : https://prove2.me/submissions/b49af1fd-b2ac-46b0-a0e7-c8dde7f78d60

import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_ca.hex_47.Def_Scott1982_Proposition53
import Definitions.hex_89.hex_21.Def_Scott1982_Proposition55
import Definitions.hex_f5.hex_99.Def_Scott1982_Proposition62
import Definitions.hex_cc.hex_3b.Def_Scott1982_Factoid32
import Definitions.hex_44.hex_61.Def_Scott1982_Theorem72
import Theorems.hex_87.hex_44.Thm_Scott1982_InfoSys_element_toApproxMap_approxMap_toElement
import Theorems.hex_84.hex_33.Thm_Scott1982_InfoSys_approxMap_toElement_element_toApproxMap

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
namespace Scott1982.InfoSys
theorem _root_.solution {α : Type u} {β : Type v} [DecidableEq α] [DecidableEq β]
    (A : InfoSys α) (B : InfoSys β) :
    (∀ f : ApproximableMap A B,
      element_toApproxMap A B (approxMap_toElement A B f) = f) ∧
    (∀ x : (functionSystem A B).Element,
      approxMap_toElement A B (element_toApproxMap A B x) = x) :=
  ⟨element_toApproxMap_approxMap_toElement A B,
    approxMap_toElement_element_toApproxMap A B⟩
end Scott1982.InfoSys
