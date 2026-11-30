-- Prove2me | solution 1 for GlobalTheory.ConsCompare.isLocalRing_span_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:01:53.520539+00:00
-- url     : https://prove2.me/submissions/20237cd1-1b9d-4c91-ac2a-3cefbdc7baf2

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_df.hex_b1.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CharPolyRootsConstruction
import Definitions.hex_7d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharpolyBlockAndInvariantUnderStabilizerNilradic
import Definitions.hex_ca.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AutCongrContinuousCycInertia
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ConsCompare
namespace GlobalTheory.ConsCompare
theorem _root_.solution : ∀ (O B X : Type) [CommRing O] [IsLocalRing O] [CommRing B] [IsLocalRing B] [Algebra O B] [IsLocalHom (algebraMap O B)] [Finite X] [Nonempty X] (T : Subalgebra O (X → O)) (T₁ : Subalgebra B (X → B)), IsLocalRing T → Subalgebra.toSubmodule T₁ = Submodule.span B ((fun (f : X → O) (x : X) => algebraMap O B (f x)) '' (T : Set (X → O))) → IsLocalRing T₁ := by
  intro O B X _ _ _ _ _ _ _ _ T T₁ hT hs
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have h0 : ∀ f ∈ T, ∀ x, f x - f x₀ ∈ IsLocalRing.maximalIdeal O := by
    intro f hf x
    by_contra hx
    let u : T := ⟨f, hf⟩ - algebraMap O T (f x₀)
    let v : T := algebraMap O T (f x) - ⟨f, hf⟩
    have huv : IsUnit (u + v) := by
      have : u + v = algebraMap O T (f x - f x₀) := by simp [u, v]
      rw [this]
      exact (IsLocalRing.notMem_maximalIdeal.1 hx).map _
    rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add huv with h | h
    · have := h.map ((Pi.evalRingHom (fun _ : X => O) x₀).comp T.val.toRingHom)
      simp [u] at this
    · have := h.map ((Pi.evalRingHom (fun _ : X => O) x).comp T.val.toRingHom)
      simp [v] at this
  have h1 : ∀ f ∈ T₁, ∀ x, f x - f x₀ ∈ IsLocalRing.maximalIdeal B := by
    intro f hf x
    rw [← Subalgebra.mem_toSubmodule, hs] at hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨g, hg, rfl⟩ := hf
      show algebraMap O B _ - algebraMap O B _ ∈ _
      rw [← map_sub]
      exact IsLocalRing.map_maximalIdeal_le _ (Ideal.mem_map_of_mem _ (h0 g hg x))
    | zero => simp
    | add f g _ _ hf hg =>
      have := Ideal.add_mem _ hf hg
      simp only [Pi.add_apply]
      rwa [← add_sub_add_comm] at this
    | smul b f _ hf =>
      have := Ideal.mul_mem_left _ b hf
      simp only [Pi.smul_apply, smul_eq_mul]
      rwa [mul_sub] at this
  have hint : Algebra.IsIntegral T₁ (X → B) := Algebra.IsIntegral.tower_top (R := B)
  have hl : IsLocalHom (algebraMap T₁ (X → B)) := Algebra.IsIntegral.isLocalHom T₁ (X → B)
  have hu : ∀ f : T₁, IsUnit ((f : X → B) x₀) → IsUnit f := fun f hf => by
    refine hl.map_nonunit f (Pi.isUnit_iff.2 fun x => ?_)
    by_contra hx
    have := Ideal.sub_mem _ ((IsLocalRing.mem_maximalIdeal _).2 hx) (h1 f f.2 x)
    exact (IsLocalRing.mem_maximalIdeal _).1 (by simpa using this) hf
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun f => ?_
  exact (IsLocalRing.isUnit_or_isUnit_one_sub_self ((f : X → B) x₀)).imp (hu f) (hu (1 - f))
end GlobalTheory.ConsCompare
