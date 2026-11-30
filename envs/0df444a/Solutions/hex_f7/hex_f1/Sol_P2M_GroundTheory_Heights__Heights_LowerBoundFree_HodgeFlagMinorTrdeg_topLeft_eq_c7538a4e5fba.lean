-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_topLeft_eq_c7538a4e5fba
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:59:33.412094+00:00
-- url     : https://prove2.me/submissions/47503f3f-7290-4b04-ac40-cd528d40ad30

import Mathlib
import Definitions.hex_70.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFlagMinorTrdeg
import Definitions.hex_22.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagRatioTrdeg
import Definitions.hex_dc.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHodgeFlagMinorTrdeg
import Theorems.hex_e0.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_renFr_algebraMap_8c1250716e06

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
variable (F : Type) [Field F] (Ψ : Type)
variable {n j : ℕ} (h : j ≤ n)
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
theorem _root_.solution (τ : Ψ) : topLeft h (genMat0Fr F Ψ n j τ) = (genMatFr F Ψ j τ).map (φA F Ψ h) := by
  ext r c
  have hc : ¬ (j ≤ (Fin.castLE h c : ℕ)) := by simp
  simp only [topLeft, genMat0Fr, Matrix.submatrix_apply, Matrix.of_apply, Matrix.map_apply, genMatFr, φA,
    renFr_algebraMap, rename_X, hc, and_false, if_false]
  rfl
end GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
