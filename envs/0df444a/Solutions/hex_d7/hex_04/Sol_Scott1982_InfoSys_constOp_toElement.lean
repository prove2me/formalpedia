-- Prove2me | solution 1 for Scott1982.InfoSys.constOp_toElement
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:27:26.760342+00:00
-- url     : https://prove2.me/submissions/bc9db4eb-ffbb-40bc-b060-d8e06a9bb6cc

import Definitions.hex_44.hex_61.Def_Scott1982_Theorem72
import Definitions.hex_c2.hex_61.Def_Scott1982_Proposition56
import Definitions.hex_d0.hex_31.Def_Scott1982_Factoid76
import Theorems.hex_4c.hex_c5.Thm_Scott1982_InfoSys_pairMap_comp_fst_snd_toElement
import Theorems.hex_1f.hex_60.Thm_Scott1982_InfoSys_constOp_uncurry
import Theorems.hex_70.hex_2d.Thm_Scott1982_Constructive_mem_funion
import Theorems.hex_c8.hex_c9.Thm_Scott1982_InfoSys_ApproximableMap_comp_toElement
import Theorems.hex_f8.hex_b8.Thm_Scott1982_InfoSys_ApproximableMap_constMap_unique
import Theorems.hex_8d.hex_b4.Thm_Scott1982_InfoSys_ApproximableMap_mem_toElement
import Theorems.hex_0f.hex_36.Thm_Scott1982_InfoSys_applyMap_toElement
import Theorems.hex_84.hex_33.Thm_Scott1982_InfoSys_approxMap_toElement_element_toApproxMap
import Theorems.hex_73.hex_fd.Thm_Scott1982_InfoSys_fstMap_pairElements
attribute [local simp] Scott1982.Constructive.mem_funion
attribute [local simp] Scott1982.InfoSys.ApproximableMap.mem_toElement



set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
open ApproximableMap
set_option linter.unusedSectionVars false
variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable (A : InfoSys α) (B : InfoSys β) (C : InfoSys γ)
namespace Scott1982.InfoSys
theorem _root_.solution (b : B.Element) :
    (constOp A B).toElement b =
      approxMap_toElement A B (constMap (A := A) b) := by
  have huniq :
      element_toApproxMap A B ((constOp A B).toElement b) = constMap (A := A) b := by
    refine constMap_unique (A := A) b _ fun x => ?_
    have hpair := pairMap_comp_fst_snd_toElement (constOp A B) b x
    calc
      (element_toApproxMap A B ((constOp A B).toElement b)).toElement x
          = (uncurryMap B A B (constOp A B)).toElement (pairElements B A b x) := by
              simp only [uncurryMap, comp_toElement]
              rw [hpair, applyMap_toElement]
          _ = (fstMap B A).toElement (pairElements B A b x) := by rw [constOp_uncurry]
          _ = b := fstMap_pairElements B A b x
  rw [← huniq, approxMap_toElement_element_toApproxMap]
end Scott1982.InfoSys
