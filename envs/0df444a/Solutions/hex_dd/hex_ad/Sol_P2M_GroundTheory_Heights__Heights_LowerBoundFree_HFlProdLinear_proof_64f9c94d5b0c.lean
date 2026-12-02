-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_HFlProdLinear_proof_64f9c94d5b0c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:14:05.315127+00:00
-- url     : https://prove2.me/submissions/b12e15a2-5b41-417d-aa40-3b165f465e7d

import Mathlib
import Definitions.hex_58.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagGrassSteps
import Definitions.hex_c1.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PRFormula
import Definitions.hex_b5.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmAExpand
import Definitions.hex_4e.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHFlProdLinear
import Theorems.hex_29.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagHeightMultilinear_I_fsHerm_sum_c920ea789a43
import Theorems.hex_42.hex_88.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagHeightMultilinear_hFl_sum_monomial_5ea69ff34fc7
import Theorems.hex_b5.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagHeightMultilinear_C_mul_prod_linForm_3831a9c346e7
import Theorems.hex_08.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagHeightMultilinear_hFlMono_sum_single_31cdeec8551d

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open FlagHeightMultilinear
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
namespace HFlProdLinear
theorem _root_.solution (hA : FlagArithVar.Statement) : HFlProdLinear.Statement := by
  intro II Ψ _ _ _ N d c ℓ hII hN hd
  subst hd
  have hP := hA Ψ N hN
  have hI := hII (FlBlock Ψ N) (FlIdx Ψ N)
  rw [C_mul_prod_linForm, hFl_sum_monomial]
  have hlin : (fun i => linLine Ψ N (ℓ i)) =
      fun i => fsHerm (FlIdx Ψ N) (∑ p, ℓ i p • xDeg Ψ N p) := by
    funext i
    unfold linLine linDeg
    congr 1
    funext q
    simp [Finset.sum_apply]
  rw [hlin, I_fsHerm_sum hI hP, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hFlMono_sum_single Ψ N II hII hP r]
  simp only [xLine]
  push_cast
  ring
end HFlProdLinear
end GroundTheory.Heights₂.Heights.LowerBoundFree
