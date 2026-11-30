-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_eval__blockVar_of_isMultiHomog_66b7247bda83
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:20:16.100139+00:00
-- url     : https://prove2.me/submissions/7bf3bd39-0d85-4dea-989f-9a43f1551da8

import Mathlib
import Definitions.hex_a1.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpFibreSemilocalCut
import Definitions.hex_99.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpModel
import Definitions.hex_ab.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_LiftFormNotMemBlowUpOf
import Definitions.hex_df.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_ContractRelevant
import Definitions.hex_c2.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpValuationCentre
import Theorems.hex_19.hex_49.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_eval__blockScale_e52a7fad7c7e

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
theorem _root_.solution (g : R →+* κ) (c : (Σ k, ι k) → κ) {F : MRing ι R} {b : K → ℕ}
    (hF : IsMultiHomog F b) :
    eval₂ ((C : κ →+* MvPolynomial K κ).comp g) (fun s => X s.1 * C (c s)) F =
      monomial (Finsupp.equivFunOnFinite.symm b) (eval₂ g c F) := by
  rw [eval₂_blockScale _ _ _ hF]
  have h1 : eval₂ ((C : κ →+* MvPolynomial K κ).comp g) (fun s => C (c s)) F = C (eval₂ g c F) :=
    (eval₂_comp_left C g c F).symm
  rw [h1, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [Finsupp.coe_equivFunOnFinite_symm]
  ring
end GroundTheory.Heights₂.Heights.NumbersDVR
