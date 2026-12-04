-- Prove2me | solution 1 for GlobalTheory.FlagBase.OneClass.covol_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T04:33:12.568493+00:00
-- url     : https://prove2.me/submissions/e17de013-cbcf-45d7-aea5-6c6c4e2ef2bc

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_41.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsSatFlagOne
import Definitions.hex_58.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryIwasawaIntegrationFormulaRealPlaceStatement
import Definitions.hex_8a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalIntegralPointsCovolumeStatement
import Definitions.hex_ba.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsSaturatedIsotropicFlagOfAdaptedBasisStatement
import Definitions.hex_5e.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsTotallyIsotropicFlagComplexifiedSaturatedFlagStatement
import Definitions.hex_04.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGaugeMeasuresIsotropicFlagParabolicStatement
import Definitions.hex_5a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutInstDegreeRootDiscriminantRankStatement
import Definitions.hex_21.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompositionUnitaryIsotropicFlagStatement
import Definitions.hex_ec.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeviFactorIntegralModIntegralPointsLeStatement
import Definitions.hex_4c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GradedPieceSizesUnipotentLeviCompactMoveStatement
import Definitions.hex_2b.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMeasurableCosetSectionStatement
import Definitions.hex_c9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetIwasawaSliceOfTransversalStatement
import Definitions.hex_19.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaSliceIndicatorLintegralLeStatement
import Definitions.hex_bf.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaNMKIntegrationPiProductStatement
import Definitions.hex_58.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableFlagLocalSizesUnitaryStatement
import Definitions.hex_ac.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsRiemannianHaarOnSubgroupMapMulRightUnitaryStatement
import Definitions.hex_3e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagUnipotentRadicalClosedSubgroupKeepsStatement
import Definitions.hex_13.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroupsStatement
import Definitions.hex_53.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagGradedPieceSizesStabiliserMulStatement
import Definitions.hex_39.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagLatticeStabiliserRealGroupMulMemStatement
import Definitions.hex_5f.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagLayerProductMeasureMulProdLocalStatement
import Definitions.hex_00.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagClassMeasureBoundLatticeStabiliser
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_85.hex_80.Thm_GlobalTheory_FibrePolar_glue_none
import Theorems.hex_27.hex_24.Thm_GlobalTheory_FibrePolar_glue_some
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_de.hex_48.Thm_GlobalTheory_T_iwasawa_slice_indicator_lintegral_le
import Theorems.hex_2e.hex_be.Thm_GlobalTheory_T_measurableSet_iwasawa_slice_of_transversal
import Theorems.hex_6b.hex_42.Thm_GlobalTheory_mem_prodLpLattice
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
import Theorems.hex_b8.hex_37.Thm_P2M_GlobalTheory_T_exists_measurable_coset_section__d2f46f46bdc9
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
attribute [local simp] GlobalTheory.FibrePolar.glue_none
attribute [local simp] GlobalTheory.FibrePolar.glue_some
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.Inertia.negIndex_neg
attribute [local simp] GlobalTheory.Inertia.posIndex_neg
attribute [local simp] GlobalTheory.mem_prodLpLattice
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open GlobalTheory GlobalTheory.FlagBase GlobalTheory.FlagBase.OneClass
namespace GlobalTheory.FlagBase.OneClass
theorem _root_.solution {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] (N M K : Subgroup G) (hN : IsClosed (N : Set G)) (hM : IsClosed (M : Set G))
    (hK : IsClosed (K : Set G)) (hnorm : ∀ m ∈ M, ∀ u ∈ N, m * u * m⁻¹ ∈ N)
    (huniq : ∀ u ∈ N, ∀ m ∈ M, u * m ∈ K → u = 1) (hdec : ∀ g, ∃ u ∈ N, ∃ m ∈ M, ∃ k ∈ K, g = u * m * k)
    (μ μN μM μK : Measure G) [SFinite μN] [SFinite μM] [SFinite μK] (δ w : G → ENNReal) (hδ : Measurable δ)
    (h1 : μN (N : Set G)ᶜ = 0) (h2 : μM (M : Set G)ᶜ = 0) (h3 : μK (K : Set G)ᶜ = 0) (h4 : μK Set.univ = 1)
    (hr : ∀ l ∈ K ⊓ M, μM.map (fun g => g * l) = μM) (hδr : ∀ l ∈ K ⊓ M, ∀ m ∈ M, δ (m * l) = δ m)
    (C c R t : ENNReal) (hc0 : c ≠ 0) (hc : c ≠ ⊤) (hR0 : R ≠ 0) (hR : R ≠ ⊤) (ht0 : t ≠ 0) (ht : t ≠ ⊤)
    (hform : ∀ φ : G → ENNReal, Measurable φ →
      C * ∫⁻ g, φ g ∂μ = c * ∫⁻ u, ∫⁻ m, δ m * ∫⁻ k, φ (u * m * k) ∂μK ∂μM ∂μN)
    (Γ ΓN ΓM A Z : Set G) (hZ : MeasurableSet Z) (hmul : ∀ x ∈ Γ, ∀ y ∈ Γ, x * y ∈ Γ)
    (hΓN : ∀ x ∈ ΓN, x ∈ Γ) (hΓM : ∀ m ∈ ΓM, m ∈ M ∧ ∃ g ∈ Γ, ∃ u ∈ N, g = u * m)
    (hΓN' : ∀ x ∈ ΓN, x ∈ N)
    (hA : ∀ γ ∈ Γ, ∀ g ∈ A, γ * g ∈ A) (hAZ : ∀ u ∈ N, ∀ m ∈ M, ∀ k ∈ K, u * m * k ∈ A → m ∈ Z)
    (hw : ∀ m ∈ M, m ∈ Z → t * δ m ≤ w m) (hcN : covol ΓN μN N ≤ R * t) :
    C * covol Γ μ A ≤ c * R * covol ΓM (μM.withDensity w) M := by
  obtain ⟨σ, hσ, hσ1, hσ2⟩ := GlobalTheory.T.exists_measurable_coset_section' G (K ⊓ M) (by rw [Subgroup.coe_inf]; exact hK.inter hM)
  have hκ : ∀ k, k * (σ k)⁻¹ ∈ K ⊓ M := fun k => by simpa using (K ⊓ M).inv_mem (hσ1 k)
  have key : ∀ DN DM : Set G, MeasurableSet DN → MeasurableSet DM → (∀ x ∈ (N : Set G), ∃ γ ∈ ΓN, γ * x ∈ DN) →
      (∀ x ∈ (M : Set G), ∃ γ ∈ ΓM, γ * x ∈ DM) → C * covol Γ μ A ≤ c * (μN DN * ∫⁻ m in DM ∩ Z, δ m ∂μM) := by
    intro DN DM hDN hDM cN cM
    obtain ⟨D, hD, hiff⟩ := GlobalTheory.T.measurableSet_iwasawa_slice_of_transversal G N M K σ hN.measurableSet hM.measurableSet hK.measurableSet hσ hσ1 hσ2
      hnorm huniq DN (DM ∩ Z) hDN (hDM.inter hZ)
    have hcov : ∀ x ∈ A, ∃ γ ∈ Γ, γ * x ∈ D := by
      intro x hx
      obtain ⟨u, hu, m, hm, k, hk, rfl⟩ := hdec x
      obtain ⟨γM, hγM, hγD⟩ := cM (m * (k * (σ k)⁻¹)) (M.mul_mem hm (hκ k).2)
      obtain ⟨hγM', γ, hγ, u₀, hu₀, rfl⟩ := hΓM γM hγM
      have hu' : u₀ * (γM * u * γM⁻¹) ∈ N := N.mul_mem hu₀ (hnorm _ hγM' _ hu)
      obtain ⟨γN, hγN, hγD'⟩ := cN _ hu'
      have hγ' := hmul _ (hΓN _ hγN) _ hγ
      refine ⟨_, hγ', ?_⟩
      have e : γN * (u₀ * γM) * (u * m * k) = γN * (u₀ * (γM * u * γM⁻¹)) * (γM * m) * k := by group
      have e' : γN * (u₀ * γM) * (u * m * k) =
          γN * (u₀ * (γM * u * γM⁻¹)) * (γM * m * (k * (σ k)⁻¹)) * σ k := by group
      have hσK : σ k ∈ K := by simpa using K.mul_mem (hσ1 k).1 hk
      have hZ' := hA _ hγ' _ hx
      rw [e'] at hZ'
      have hN' := N.mul_mem (hΓN' _ hγN) hu'
      have hM' := M.mul_mem hγM' hm
      rw [e, hiff _ hN' _ hM' _ hk]
      exact ⟨hγD', by rwa [mul_assoc], hAZ _ hN' _ (M.mul_mem hM' (hκ k).2) _ hσK hZ'⟩
    calc C * covol Γ μ A ≤ C * μ D := by
          gcongr
          exact iInf_le_of_le D (iInf_le_of_le hD (iInf_le _ hcov))
      _ = C * ∫⁻ g, D.indicator 1 g ∂μ := by rw [lintegral_indicator_one hD]
      _ ≤ _ := by
          rw [hform _ (measurable_one.indicator hD)]
          gcongr
          exact GlobalTheory.T.iwasawa_slice_indicator_lintegral_le G N M K μN μM μK δ (fun k => k * (σ k)⁻¹) D DN (DM ∩ Z) hδ
            (measurable_id.mul hσ.inv) hDN (hDM.inter hZ) h1 h2 h3 h4 (fun k _ => hκ k) hr hδr
            (fun u hu m hm k hk h => (hiff u hu m hm k hk).1 h)
  have hcR0 : c * R ≠ 0 := mul_ne_zero hc0 hR0
  have hcR : c * R ≠ ⊤ := ENNReal.mul_ne_top hc hR
  rw [show covol ΓM (μM.withDensity w) M = ⨅ (D : Set G) (_ : MeasurableSet D)
    (_ : ∀ x ∈ (M : Set G), ∃ γ ∈ ΓM, γ * x ∈ D), μM.withDensity w D from rfl]
  simp only [ENNReal.mul_iInf_of_ne hcR0 hcR, le_iInf_iff]
  intro DM hDM cM
  have hX : t * ∫⁻ m in DM ∩ Z, δ m ∂μM ≤ μM.withDensity w DM := by
    rw [withDensity_apply _ hDM, ← lintegral_const_mul _ hδ]
    refine le_trans (lintegral_mono_ae ?_) (lintegral_mono_set (μ := μM) (f := w) (Set.inter_subset_left (t := Z)))
    filter_upwards [ae_restrict_mem (hDM.inter hZ), ae_restrict_of_ae (mem_ae_iff.2 h2)] with m hm hm'
    exact hw m hm' hm.2
  by_cases hT : ∫⁻ m in DM ∩ Z, δ m ∂μM = ⊤
  · rw [hT, ENNReal.mul_top ht0, top_le_iff] at hX
    rw [hX, ENNReal.mul_top hcR0]
    exact le_top
  by_cases h0 : ∫⁻ m in DM ∩ Z, δ m ∂μM = 0
  · have hne : covol ΓN μN N ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top hR ht) hcN
    have hlt := hne.lt_top
    simp only [covol, iInf_lt_iff] at hlt
    obtain ⟨DN, hDN, cN, -⟩ := hlt
    have := key DN DM hDN hDM cN cM
    rw [h0, mul_zero, mul_zero] at this
    exact this.trans (zero_le)
  calc C * covol Γ μ A ≤ (c * ∫⁻ m in DM ∩ Z, δ m ∂μM) * covol ΓN μN N := by
        rw [show covol ΓN μN N = ⨅ (D : Set G) (_ : MeasurableSet D)
          (_ : ∀ x ∈ (N : Set G), ∃ γ ∈ ΓN, γ * x ∈ D), μN D from rfl]
        simp only [ENNReal.mul_iInf_of_ne (mul_ne_zero hc0 h0) (ENNReal.mul_ne_top hc hT), le_iInf_iff]
        intro DN hDN cN
        refine (key DN DM hDN hDM cN cM).trans_eq (by ring)
    _ ≤ (c * ∫⁻ m in DM ∩ Z, δ m ∂μM) * (R * t) := by gcongr
    _ = c * R * (t * ∫⁻ m in DM ∩ Z, δ m ∂μM) := by ring
    _ ≤ _ := by gcongr
end GlobalTheory.FlagBase.OneClass
