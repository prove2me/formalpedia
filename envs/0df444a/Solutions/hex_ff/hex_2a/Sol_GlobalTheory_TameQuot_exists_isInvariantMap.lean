-- Prove2me | solution 1 for GlobalTheory.TameQuot.exists_isInvariantMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T07:57:17.587415+00:00
-- url     : https://prove2.me/submissions/b0081099-2193-44a4-be2c-a4bbd27383e0

import Mathlib
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_c7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationPowApplyDivSubOneLt
import Definitions.hex_9c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowCardEq
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Theorems.hex_10.hex_1a.Thm_GlobalTheory_TameQuot_cup_product_class_eq_zero_iff
import Theorems.hex_8e.hex_a9.Thm_GlobalTheory_TameQuot_eq_zero_of_cup_product_injective
import Theorems.hex_21.hex_3a.Thm_GlobalTheory_TameQuot_cycMod_eq_one
import Theorems.hex_bd.hex_e9.Thm_GlobalTheory_TameQuot_eq_zero_of_unram
import Theorems.hex_2a.hex_83.Thm_GlobalTheory_TameQuot_exists_unram
import Theorems.hex_88.hex_cf.Thm_GlobalTheory_TameQuot_IsUnifRoot_ne_zero
import Theorems.hex_89.hex_9d.Thm_GlobalTheory_TameQuot_exists_kummer
import Theorems.hex_17.hex_5f.Thm_GlobalTheory_TameQuot_exists_isUnit_kummer
import Theorems.hex_81.hex_96.Thm_GlobalTheory_TameQuot_kummer_eq_on_Ine
import Theorems.hex_35.hex_30.Thm_GlobalTheory_TameQuot_cupT_apply
import Theorems.hex_f4.hex_ab.Thm_GlobalTheory_TameQuot_cupT_unram
import Theorems.hex_ab.hex_48.Thm_GlobalTheory_TameQuot_cupT_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_a1.Thm_GlobalTheory_TameQuot_exists_isUnifRoot
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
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
import Theorems.hex_3e.hex_50.Thm_ReciprocityTheory_Gal_exists_isFrob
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.TameQuot
open GlobalTheory GlobalTheory.TameQuot
open GlobalTheory.WeilDeligne
noncomputable section
set_option linter.unusedSectionVars false
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
  {l : ℕ} [Fact l.Prime] {n : ℕ} {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 F)}
namespace GlobalTheory.TameQuot
theorem _root_.solution (hD : LocalTateDuality) (hA : IsPlaceOver A v)
    (hl : ((l : ℕ) : 𝓞 F) ∉ v.asIdeal) (hq : normV v ≡ 1 [MOD l ^ n]) {ζ : Ω}
    (hζ : IsPrimitiveRoot ζ (l ^ n)) :
    ∃ inv : H2 (muDec F A l n) ≃ₗ[ZMod (l ^ n)] ZMod (l ^ n),
      IsInvariantMap A v ζ inv.toLinearMap := by
  have hN : l ^ n ≠ 0 := pow_ne_zero _ (Fact.out : l.Prime).ne_zero
  have : NeZero (l ^ n) := ⟨hN⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton (ZMod (l ^ 0)) := by rw [pow_zero]; infer_instance
    have := Module.subsingleton (ZMod (l ^ 0)) (H2 (muDec F A l 0))
    exact ⟨LinearEquiv.ofSubsingleton _ _, fun _ _ _ _ _ _ _ _ => Subsingleton.elim _ _⟩
  have hμ := cycMod_eq_one hA hl hq
  obtain ⟨⟨e⟩, -, -, ⟨hinj, -⟩, -⟩ := hD F Ω l n (ZMod (l ^ n)) A (trivDec F A l n) v hn hA
    continuous_snd
  obtain ⟨x₀, hx₀⟩ := exists_isUnifRoot (Ω := Ω) v (Nat.pos_of_ne_zero hN)
  obtain ⟨κ₀, hκ₀⟩ := exists_kummer (A := A) hζ hx₀
  obtain ⟨κ₀, rfl⟩ := (toMu hμ).surjective κ₀
  have hu := exists_isUnit_kummer hA hζ hx₀ hκ₀
  obtain ⟨χ₀, h1, h2, -⟩ := exists_unram (l := l) (n := n) hA
  have hw : IsUnit (e (cupT hμ χ₀ κ₀)) := by
    refine isUnit_iff_mem_nonZeroDivisors_of_finite.2 (mem_nonZeroDivisors_iff_right.2 fun r hr => ?_)
    have hr' : r • cupT hμ χ₀ κ₀ = 0 := e.injective (by rw [map_smul, map_zero]; exact hr)
    obtain ⟨φ, hφ⟩ := exists_isFrob hA
    have h6 := eq_zero_of_cup_product_injective _ hμ _ hinj (r • χ₀) (fun y => by
      obtain ⟨b, -, h3⟩ := cupT_eq hμ hA hl hu y
      have h4 := h3 (r • χ₀) fun g hg => by simp [h1 g hg]
      rw [map_smul (cupT hμ), LinearMap.smul_apply, hr', smul_zero, neg_zero, cupT_apply, cupMu,
        cup_product_class_eq_zero_iff] at h4
      obtain ⟨c, hc, h5⟩ := h4
      refine ⟨c, hc, fun g k => ?_⟩
      have h7 := h5 g k
      rw [muDec_apply hμ, muDec_apply hμ] at h7
      exact h7) ⟨φ, hφ.1⟩
    simpa [h2 ⟨φ, hφ.1⟩ hφ] using h6
  obtain ⟨w, hw⟩ := hw
  refine ⟨e.trans (LinearEquiv.smulOfUnit w⁻¹), fun x hx κ hκ χ hχ φ hφ => ?_⟩
  obtain ⟨κ, rfl⟩ := (toMu hμ).surjective κ
  have h3 := cupT_unram hμ hA hχ (b := κ - κ₀) fun g hg => sub_eq_zero.2
    (kummer_eq_on_Ine hA hl hζ hx hx₀ hg (hκ g) (hκ₀ g))
  have h4 : χ = χ.1 φ • χ₀ := sub_eq_zero.1 (eq_zero_of_unram hA _
    (fun g hg => by simp [hχ g hg, h1 g hg]) hφ (by simp [h2 φ hφ]))
  rw [map_sub, sub_eq_zero] at h3
  rw [← cupT_apply, h3]
  conv_lhs => rw [h4, map_smul, LinearMap.smul_apply, map_smul]
  change χ.1 φ * ((↑w⁻¹ : ZMod (l ^ n)) * e (cupT hμ χ₀ κ₀)) = _
  rw [← hw, Units.inv_mul, mul_one]
end GlobalTheory.TameQuot
