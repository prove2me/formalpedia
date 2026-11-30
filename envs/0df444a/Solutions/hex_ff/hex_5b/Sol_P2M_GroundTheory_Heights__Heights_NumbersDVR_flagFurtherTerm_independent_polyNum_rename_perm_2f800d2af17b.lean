-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_flagFurtherTerm_independent_polyNum_rename_perm_2f800d2af17b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:29:55.538349+00:00
-- url     : https://prove2.me/submissions/d179c819-cb1a-4e2b-82ce-1ecb4abb937a

import Mathlib
import Definitions.hex_5a.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsBisFurther
import Definitions.hex_50.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsMoreMore
import Definitions.hex_24.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_FullFlag
import Definitions.hex_8a.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinPlainPolyPairNum
import Definitions.hex_03.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSymmRelabel
import Definitions.hex_66.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFlagFurtherTermIndep
import Theorems.hex_f3.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_flagFurtherTerm_independent_monoList_mapDomain_perm_f3c14408df6a
import Theorems.hex_5c.hex_35.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_flagFurtherTerm_independent_exists_equiv_of_perm_a993e73ae780
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_d6.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_rename_divDiff_eq_sum_ea3335a284c6
import Theorems.hex_79.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_SwapLoc_IsLocData_length_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR.flagFurtherTerm_independent
open plainPairNumber (term rename_divDiff_eq_sum)
namespace GroundTheory.Heights₂.Heights.NumbersDVR.flagFurtherTerm_independent
theorem _root_.solution {F : Type*} [Field F] {K : Type} [Fintype K] {κ : K → Type} [∀ k, Fintype (κ k)]
    (I : ReciprocityTheory.ChartRestriction.G.AI.I1.IFamily F κ) (W : Ideal (ReciprocityTheory.ChartRestriction.G.Geo.MRingOver F κ)) (n : ℕ)
    {m r : ℕ} (deg : Fin r → K → ℤ) (e : Fin m → Fin r) (he : Function.Injective e)
    (hsym : ∀ (L : Fin n → K → ℤ) (σ : Equiv.Perm (Fin n)), I W n (L ∘ σ) = I W n L)
    (P : MvPolynomial (Fin m) ℤ) :
    IndefiniteRowSideFullHecke.NumbersDVR.Bundles.polyNum I W n deg (rename e P) =
      IndefiniteRowSideFullHecke.NumbersDVR.Bundles.polyNum I W n (deg ∘ e) P := by
  classical
  unfold IndefiniteRowSideFullHecke.NumbersDVR.Bundles.polyNum
  rw [support_rename_of_injective he,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective he h]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [coeff_rename_mapDomain e he]
  congr 1
  have hp := monoList_mapDomain_perm deg e ν
  obtain ⟨σ, hσ⟩ := exists_equiv_of_perm hp
  have hlen := hp.length_eq
  by_cases h₂ : (IndefiniteRowSideFullHecke.NumbersDVR.Bundles.monoList (deg ∘ e) ν).length = n
  · have h₁ : (IndefiniteRowSideFullHecke.NumbersDVR.Bundles.monoList deg (Finsupp.mapDomain e ν)).length = n := hlen.trans h₂
    rw [dif_pos h₁, dif_pos h₂]
    have key := hsym (fun j => (IndefiniteRowSideFullHecke.NumbersDVR.Bundles.monoList (deg ∘ e) ν).get (Fin.cast h₂.symm j))
      ((finCongr h₁.symm).trans (σ.trans (finCongr h₂)))
    rw [← key]
    congr 1
    funext j
    simp only [Function.comp_apply, Equiv.trans_apply, finCongr_apply, Fin.cast_cast]
    rw [hσ]
    rfl
  · rw [dif_neg (fun h => h₂ (hlen.symm.trans h)), dif_neg h₂]
end GroundTheory.Heights₂.Heights.NumbersDVR.flagFurtherTerm_independent
