-- Prove2me | solution 1 for Scott1982.InfoSys.pairOp_toElement
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:27:32.096989+00:00
-- url     : https://prove2.me/submissions/926bf46c-3ea2-466a-a658-e9f97b9e1bea

import Definitions.hex_44.hex_61.Def_Scott1982_Theorem72
import Definitions.hex_c2.hex_61.Def_Scott1982_Proposition56
import Definitions.hex_d0.hex_31.Def_Scott1982_Factoid76
import Theorems.hex_4c.hex_c5.Thm_Scott1982_InfoSys_pairMap_comp_fst_snd_toElement
import Theorems.hex_ff.hex_1b.Thm_Scott1982_InfoSys_pairOp_uncurry
import Theorems.hex_74.hex_e4.Thm_Scott1982_InfoSys_pairOpUncurry_toElement
import Theorems.hex_70.hex_2d.Thm_Scott1982_Constructive_mem_funion
import Theorems.hex_c8.hex_c9.Thm_Scott1982_InfoSys_ApproximableMap_comp_toElement
import Theorems.hex_3c.hex_97.Thm_Scott1982_InfoSys_ApproximableMap_ext_iff_toElement
import Theorems.hex_8d.hex_b4.Thm_Scott1982_InfoSys_ApproximableMap_mem_toElement
import Theorems.hex_0f.hex_36.Thm_Scott1982_InfoSys_applyMap_toElement
import Theorems.hex_84.hex_33.Thm_Scott1982_InfoSys_approxMap_toElement_element_toApproxMap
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
theorem _root_.solution (f : ApproximableMap C A) (g : ApproximableMap C B) :
    (pairOp A B C).toElement
      (pairElements (functionSystem C A) (functionSystem C B)
        (approxMap_toElement C A f) (approxMap_toElement C B g)) =
      approxMap_toElement C (productSystem A B) (pairMap A B f g) := by
  let P := productSystem (functionSystem C A) (functionSystem C B)
  let fg := pairElements (functionSystem C A) (functionSystem C B)
      (approxMap_toElement C A f) (approxMap_toElement C B g)
  have huniq :
      element_toApproxMap C (productSystem A B) ((pairOp A B C).toElement fg) =
        pairMap A B f g := by
    refine (ext_iff_toElement _ _).2 fun x => ?_
    have hpair :=
      pairMap_comp_fst_snd_toElement (X := productSystem A B) (pairOp A B C) fg x
    calc
      (element_toApproxMap C (productSystem A B) ((pairOp A B C).toElement fg)).toElement x
          = (uncurryMap P C (productSystem A B) (pairOp A B C)).toElement
              (pairElements P C fg x) := by
              simp only [uncurryMap, comp_toElement]
              rw [hpair, applyMap_toElement]
          _ = (pairOpUncurry A B C).toElement (pairElements P C fg x) := by
              rw [pairOp_uncurry]
          _ = (pairMap A B f g).toElement x := pairOpUncurry_toElement A B C f g x
  rw [← huniq, approxMap_toElement_element_toApproxMap]
end Scott1982.InfoSys
