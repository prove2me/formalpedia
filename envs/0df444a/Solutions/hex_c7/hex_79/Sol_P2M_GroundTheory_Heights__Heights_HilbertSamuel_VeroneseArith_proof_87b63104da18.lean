-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseArith_proof_87b63104da18
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:17:03.619937+00:00
-- url     : https://prove2.me/submissions/44987f1e-29b6-4445-acd4-30727be8446a

import Mathlib
import Definitions.hex_5d.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecondVeroneseParts
import Definitions.hex_8d.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStB
import Definitions.hex_9d.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PVeroneseArith
import Theorems.hex_42.hex_64.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseArith_t_ne_zero_3cad6da98e8e
import Theorems.hex_f6.hex_19.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseArith_isProjFrame_sq_b150bf261de1
import Theorems.hex_11.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_X_mem_coordIdeal_iff
import Theorems.hex_22.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isHorizontal_coordIdeal
import Theorems.hex_d5.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isMultiHomogIdeal_coordIdeal
import Theorems.hex_08.hex_9b.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_ringKrullDim_quot_of_frame
import Theorems.hex_01.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_coordIdeal_isPrime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseArith
open Veronese
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseArith
theorem _root_.solution : VeroneseArith.Statement := by
  intro D _
  refine ⟨⟨()⟩, ⟨coordIdeal_isPrime ℤ _, isMultiHomogIdeal_coordIdeal _, ?_⟩, isHorizontal_coordIdeal _, ?_⟩
  · intro k
    refine ⟨⟨(0, 0), le_rfl⟩, ?_⟩
    rw [X_mem_coordIdeal_iff]
    exact mul_ne_zero (t_ne_zero D 0) (t_ne_zero D 0)
  · rw [ringKrullDim_quot_of_frame _ (sq D) (isProjFrame_sq D), Fintype.card_unit]
end GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseArith
