-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelCurvesLift_hyps_fda0f093b273
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:41:10.818587+00:00
-- url     : https://prove2.me/submissions/d0450f6a-1f11-40a7-83fc-85bc22758128

import Mathlib
import Definitions.hex_e8.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_BaseComap
import Definitions.hex_31.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_OneBlockPnPt
import Theorems.hex_94.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelCurvesLift_oneBlock_pnPt_d78a7602826c
import Theorems.hex_cd.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_isMultiProjPrime_bot_dfd17cf75014


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver)
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace ModelCurvesLift
theorem _root_.solution (F : Type) [Field F] :
    IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase F (IndefiniteRowSideFullHecke.Kleiman2.pnPt F 1) () ∧
      NumbersDVR.IsMultiProjPrime (mIdealOver F (IndefiniteRowSideFullHecke.Kleiman2.oneBlock
        (IndefiniteRowSideFullHecke.Kleiman2.blockVec (IndefiniteRowSideFullHecke.Kleiman2.pnPt F 1) () ∘ (Equiv.refl (Fin (1 + 1))).symm))) := by
  refine ⟨IndefiniteRowSideFullHecke.Kleiman2.isModelWithBase_pnPt F 1, ?_⟩
  rw [ModelCurvesLift.oneBlock_pnPt, IndefiniteRowSideFullHecke.Kleiman2.mIdealOver_pnPt]
  exact NumbersDVR.isMultiProjPrime_bot
end ModelCurvesLift
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
