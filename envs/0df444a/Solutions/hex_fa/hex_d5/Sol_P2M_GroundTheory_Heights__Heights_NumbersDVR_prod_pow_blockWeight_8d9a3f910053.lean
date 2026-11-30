-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_prod_pow_blockWeight_8d9a3f910053
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:03:21.004555+00:00
-- url     : https://prove2.me/submissions/e07048bb-46cd-45ed-b3d3-4e9df6bb7dba

import Mathlib
import Definitions.hex_a1.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpFibreSemilocalCut
import Definitions.hex_99.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpModel
import Definitions.hex_ab.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_LiftFormNotMemBlowUpOf
import Definitions.hex_df.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_ContractRelevant
import Definitions.hex_c2.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpValuationCentre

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
universe u
variable {K : Type*} [Fintype K] [DecidableEq K] {ι : K → Type*} {R T : Type*} [CommRing R] [CommRing T]
namespace GroundTheory.Heights₂.Heights.NumbersDVR
theorem _root_.solution (t : K → T) (d : (Σ k, ι k) →₀ ℕ) :
    ∏ k, t k ^ (Finsupp.weight (blockWeight ι) d k) = ∏ s ∈ d.support, t s.1 ^ d s := by
  rw [Finsupp.weight_apply]
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, blockWeight, smul_eq_mul]
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [Finset.prod_eq_single s.1 (fun k _ hk => by simp [hk]) (by simp)]
  simp
end GroundTheory.Heights₂.Heights.NumbersDVR
