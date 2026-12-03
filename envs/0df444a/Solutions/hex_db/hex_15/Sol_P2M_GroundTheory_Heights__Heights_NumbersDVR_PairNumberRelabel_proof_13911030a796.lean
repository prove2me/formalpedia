-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberRelabel_proof_13911030a796
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T08:36:47.998051+00:00
-- url     : https://prove2.me/submissions/06ed951c-bd14-4746-b4c6-55f35eda62a7

import Mathlib
import Definitions.hex_f7.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsPairNumberRelabel
import Definitions.hex_7a.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_IntNumRelabel
import Definitions.hex_b0.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PRenameMultiHomog
import Definitions.hex_b5.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PRenameMultiProjPrime
import Definitions.hex_ad.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PExistsUniqueRelabel
import Definitions.hex_f5.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumberRelabel
import Theorems.hex_55.hex_45.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberRelabel_map_rename_eq_b2ed89479a26
import Theorems.hex_96.hex_63.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberRelabel_isModelOver_map_004993793bf9
import Theorems.hex_5a.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberRelabel_isVerticalDivisor_map_269e0f2bd5fc
import Theorems.hex_7d.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberRelabel_pairNum_map_fac5ddb4c812

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
namespace GroundTheory.Heights₂.Heights.NumbersDVR
namespace PairNumberRelabel
theorem _root_.solution : PairNumberRelabel.Statement := by
  intro O _ _ _ ϖ K₁ _ _ ι₁ _ K₂ _ _ ι₂ _ e σ hσ P
  rw [PairNumberRelabel.map_rename_eq σ P]
  exact ⟨fun d h => PairNumberRelabel.isModelOver_map e σ hσ P d h,
    fun b f g h => PairNumberRelabel.isVerticalDivisor_map e σ hσ P ϖ b f g h,
    fun n x x' f g Gs Q => PairNumberRelabel.pairNum_map e σ hσ P x x' f g Gs Q⟩
end PairNumberRelabel
end GroundTheory.Heights₂.Heights.NumbersDVR
