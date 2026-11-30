-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_eval__blockVar_component_36b74d618c69
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:31:45.869291+00:00
-- url     : https://prove2.me/submissions/7cf95864-5e97-468d-953a-c478cf6ca164

import Mathlib
import Definitions.hex_a1.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpFibreSemilocalCut
import Definitions.hex_99.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpModel
import Definitions.hex_ab.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_LiftFormNotMemBlowUpOf
import Definitions.hex_df.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_ContractRelevant
import Definitions.hex_c2.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpValuationCentre
import Theorems.hex_ca.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_eval__blockVar_of_isMultiHomog_66b7247bda83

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
variable {κ : Type*} [CommRing κ]
namespace GroundTheory.Heights₂.Heights.NumbersDVR
theorem _root_.solution (g : R →+* κ) (c : (Σ k, ι k) → κ) (F : MRing ι R) (b : K → ℕ) :
    eval₂ ((C : κ →+* MvPolynomial K κ).comp g) (fun s => X s.1 * C (c s))
        (weightedHomogeneousComponent (blockWeight ι) b F) =
      monomial (Finsupp.equivFunOnFinite.symm b)
        (coeff (Finsupp.equivFunOnFinite.symm b)
          (eval₂ ((C : κ →+* MvPolynomial K κ).comp g) (fun s => X s.1 * C (c s)) F)) := by
  induction F using MvPolynomial.induction_on' with
  | monomial d r =>
    have hd : IsMultiHomog (monomial d r : MRing ι R) (Finsupp.weight (blockWeight ι) d) :=
      isWeightedHomogeneous_monomial _ _ _ rfl
    rw [eval₂_blockVar_of_isMultiHomog g c hd, coeff_monomial]
    by_cases h : Finsupp.weight (blockWeight ι) d = b
    · subst h
      rw [hd.weightedHomogeneousComponent_same, eval₂_blockVar_of_isMultiHomog g c hd, if_pos rfl]
    · have h0 : weightedHomogeneousComponent (blockWeight ι) b (monomial d r : MRing ι R) = 0 := by
        rw [weightedHomogeneousComponent_of_mem (p := (monomial d r : MRing ι R))
          (n := Finsupp.weight (blockWeight ι) d) hd, if_neg (Ne.symm h)]
      rw [h0, if_neg (fun h' => h (Finsupp.equivFunOnFinite.symm.injective h')), eval₂_zero, map_zero]
  | add p q hp hq =>
    rw [map_add, eval₂_add, hp, hq, eval₂_add, coeff_add, map_add]
end GroundTheory.Heights₂.Heights.NumbersDVR
