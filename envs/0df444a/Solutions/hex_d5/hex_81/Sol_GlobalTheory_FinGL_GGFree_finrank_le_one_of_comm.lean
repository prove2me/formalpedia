-- Prove2me | solution 1 for GlobalTheory.FinGL.GGFree.finrank_le_one_of_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:27:26.597128+00:00
-- url     : https://prove2.me/submissions/ab9c96da-1921-4e44-9625-3f0621b8e539

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Definitions.hex_75.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerSpaceDimFiniteGLLeOne
import Theorems.hex_ff.hex_81.Thm_GlobalTheory_FinGL_GGFree_span_orbit
import Theorems.hex_7d.hex_e0.Thm_GlobalTheory_FinGL_GGFree_avg_apply
import Theorems.hex_e9.hex_05.Thm_GlobalTheory_FinGL_GGFree_avg_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.GGFree
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable (τ : Representation ℂ G V) (U : Subgroup G) [Fintype U] (χ : G → ℂ)
namespace GlobalTheory.FinGL.GGFree
theorem _root_.solution [FiniteDimensional ℂ V] (hτ : τ.IsIrreducible) (h1 : χ 1 = 1)
    (hmul : ∀ u ∈ U, ∀ u' ∈ U, χ (u * u') = χ u * χ u')
    (hc : ∀ g h, avg τ U χ * τ g * avg τ U χ * τ h * avg τ U χ =
      avg τ U χ * τ h * avg τ U χ * τ g * avg τ U χ) :
    finrank ℂ (eig τ U χ) ≤ 1 := by
  have hN : (Fintype.card U : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  set E := avg τ U χ with hE
  set W := eig τ (U : Set G) χ with hW
  have hgen : ∀ w ∈ W, w ≠ 0 → ∀ P : Submodule ℂ V, (∀ h, E (τ h w) ∈ P) → W ≤ P := by
    intro w _ hw0 P hP v hv
    have h2 : (⊤ : Submodule ℂ V) ≤ P.comap E := by
      rw [← span_orbit τ hτ w hw0]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨h, rfl⟩
      exact hP h
    have h3 : E v ∈ P := h2 Submodule.mem_top
    rw [avg_apply τ U χ h1 hmul v hv] at h3
    exact (P.smul_mem_iff hN).1 h3
  have hcomm : ∀ g h, ∀ w ∈ W, E (τ g (E (τ h w))) = E (τ h (E (τ g w))) := by
    intro g h w hw
    have := LinearMap.congr_fun (hc g h) w
    simp only [Module.End.mul_apply] at this
    rw [avg_apply τ U χ h1 hmul w hw] at this
    simp only [map_smul] at this
    exact smul_right_injective V hN this
  rcases subsingleton_or_nontrivial W with hs | hs
  · simp [Module.finrank_zero_of_subsingleton]
  have hsc : ∀ g, ∃ c : ℂ, ∀ w ∈ W, E (τ g w) = c • w := by
    intro g
    let B : Module.End ℂ W := (E * τ g).restrict (p := W) (q := W) fun x _ => avg_mem τ U χ hmul _
    obtain ⟨c, hc'⟩ := Module.End.exists_eigenvalue B
    obtain ⟨w0, hw0⟩ := hc'.exists_hasEigenvector
    have e0 : E (τ g w0) = c • (w0 : V) := congrArg Subtype.val hw0.apply_eq_smul
    have := hgen w0 w0.2 (fun h => hw0.2 (Subtype.ext h)) (LinearMap.ker (E * τ g - c • LinearMap.id)) (fun h => by
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
        LinearMap.id_apply, sub_eq_zero]
      rw [hcomm g h w0 w0.2, e0, map_smul, map_smul])
    refine ⟨c, fun w hw => ?_⟩
    simpa [sub_eq_zero] using this hw
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have := hgen w w.2 (fun h => hw (Subtype.ext h)) (Submodule.span ℂ {(w : V)}) (fun h => by
    obtain ⟨c, hc'⟩ := hsc h
    rw [hc' w w.2]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  refine finrank_le_one w fun v => ?_
  obtain ⟨c, hc'⟩ := Submodule.mem_span_singleton.1 (this v.2)
  exact ⟨c, Subtype.ext hc'⟩
end GlobalTheory.FinGL.GGFree
