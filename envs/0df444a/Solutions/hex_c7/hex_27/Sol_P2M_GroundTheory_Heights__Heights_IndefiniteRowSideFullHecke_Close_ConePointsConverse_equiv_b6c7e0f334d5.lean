-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_ConePointsConverse_equiv_b6c7e0f334d5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:42:38.4392+00:00
-- url     : https://prove2.me/submissions/369b6197-b7c4-40f1-ae81-b223b392db19

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_4c.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_FunFieldEquivMemChartRingIff
import Definitions.hex_37.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_AddBlockEquivSymmChartRingMap
import Definitions.hex_a1.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsChartFormsIffIsFormSystem
import Definitions.hex_38.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ImportsFurther
import Theorems.hex_6a.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_AddBlockEq_addBlockEquiv_join_81beff3b9da8
import Theorems.hex_59.hex_02.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_AddBlockEq_addBlockEquiv_symm_conePoints_cdac442ac8de
import Theorems.hex_ae.hex_10.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_AddBlockEq_extPoints_eq_17e27f278a8b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open AddBlockEq
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
namespace ConePointsConverse
theorem _root_.solution :
    GroundTheory.Heights₂.Heights.ConePointsConverse.Statement ↔
      GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.ConePointsConverse.Statement := by
  constructor
  · intro hA ι _ _ n P D G z hz c hc
    have h := hA ι n P (split_model_to_place_model D) G.d G.g G.isFormSystem z hz c hc
    rw [addBlockEquiv_symm_conePoints] at h
    have e : (D.join z fun j ↦ evalCone z (G.g c j)) = (split_model_to_place_model D).joinPt z fun j ↦ evalCone z (G.g c j) := by
      funext o
      cases o <;> rfl
    rw [e]
    exact h
  · intro hB ι _ _ n P D d g hg z hz c hc
    have h := hB ι n P (toIndefiniteRowSideFullHecke D) (ChartForms.ofFormSystem hg) z hz c hc
    rw [extPoints_eq, ← addBlockEquiv_join]
    exact h
end ConePointsConverse
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
