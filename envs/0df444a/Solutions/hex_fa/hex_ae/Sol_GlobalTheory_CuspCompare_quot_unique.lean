-- Prove2me | solution 1 for GlobalTheory.CuspCompare.quot_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:59:52.656716+00:00
-- url     : https://prove2.me/submissions/d8dc497e-ef97-48d5-ac8a-60ce8f8b8aff

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_a6.hex_27.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_TopfBasis
import Definitions.hex_b8.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsCuspHom
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_ee.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnipotentQuotientInvariantProbability
import Definitions.hex_8b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryGroupModelsEquiv
import Definitions.hex_3e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicTransportMeasureFirst
import Theorems.hex_92.hex_cf.Thm_GlobalTheory_CuspCompare_right_invariant
import Theorems.hex_b7.hex_b1.Thm_Formalism_FrobeniusOrbits_Decomp_restrict_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_a0.hex_75.Thm_GlobalTheory_CuspDecay_measure_lt_top
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_56.hex_ee.Thm_GlobalTheory_UnipApprox_Cond_inv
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open GlobalTheory GlobalTheory.CuspCompare
open MeasureTheory Matrix
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [SecondCountableTopology H] [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
namespace GlobalTheory.CuspCompare
theorem _root_.solution (Γ : Subgroup H) [Countable Γ]
    (hfin : ∀ K : Set H, IsCompact K → (K ∩ (Γ : Set H)).Finite) (μ : Measure H) [μ.IsHaarMeasure]
    {C D : Set H} (hC : IsCompact C) (hDm : MeasurableSet D) (hDC : D ⊆ C) (hD : ∀ x : H, ∃! γ : Γ, γ • x ∈ D)
    (ν : Measure H) [IsFiniteMeasure ν]
    (hν : ∀ f : H → ℂ, (∀ γ ∈ Γ, ∀ y, f (γ * y) = f y) → ∀ g : H, ∫ m, f (m * g) ∂ν = ∫ m, f m ∂ν) :
    ∃ c : NNReal, ∀ f : H → ℂ, Measurable f → (∀ γ ∈ Γ, ∀ y, f (γ * y) = f y) →
      ∫ m, f m ∂ν = c • ∫ m in D, f m ∂μ := by
  have := right_invariant Γ μ hDm hD (ne_top_of_le_ne_top hC.measure_lt_top.ne (measure_mono hDC))
  have hset : ∀ S : Set H, MeasurableSet S → (∀ γ ∈ Γ, ∀ y, γ * y ∈ S ↔ y ∈ S) → ∀ g : H,
      ν ((fun y => y * g) ⁻¹' S) = ν S := by
    intro S hS hi g
    have h1 := hν (S.indicator 1) (fun γ hγ y => by
      by_cases h : y ∈ S <;> simp [h, hi γ hγ y]) g
    have h2 : (fun m => S.indicator (1 : H → ℂ) (m * g)) = ((fun y => y * g) ⁻¹' S).indicator fun _ => 1 := by
      funext m; rfl
    rw [h2, integral_indicator_const _ (measurable_mul_const g hS), Pi.one_def, integral_indicator_const _ hS] at h1
    simp only [Complex.real_smul, mul_one, Complex.ofReal_inj] at h1
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h1
  have hlin : ∀ F : H → ENNReal, Measurable F → (∀ γ ∈ Γ, ∀ y, F (γ * y) = F y) → ∀ g : H,
      ∫⁻ m, F (m * g) ∂ν = ∫⁻ m, F m ∂ν := by
    intro F hF hi g
    have hF' : Measurable fun m => F (m * g) := hF.comp (measurable_mul_const g)
    have : ν.map (fun m => F (m * g)) = ν.map F := by
      ext B hB
      rw [Measure.map_apply hF' hB, Measure.map_apply hF hB]
      exact hset (F ⁻¹' B) (hF hB) (fun γ hγ y => by simp only [Set.mem_preimage, hi γ hγ y]) g
    exact (lintegral_map measurable_id hF').symm.trans (this ▸ lintegral_map measurable_id hF)
  set κ : Measure H := Measure.sum fun γ : Γ => ν.map fun y => (γ : H) * y with hκ
  have hκa : ∀ A, MeasurableSet A → κ A = ∑' γ : Γ, ν ((fun y => (γ : H) * y) ⁻¹' A) := fun A hA => by
    rw [hκ, Measure.sum_apply _ hA]
    exact tsum_congr fun γ => Measure.map_apply (measurable_const_mul _) hA
  have hκl : ∀ A, MeasurableSet A → κ A = ∫⁻ m, ∑' γ : Γ, A.indicator (1 : H → ENNReal) (γ * m) ∂ν := fun A hA => by
    rw [hκa A hA, lintegral_tsum (f := fun (γ : Γ) m => A.indicator (1 : H → ENNReal) (γ * m)) fun γ =>
      ((measurable_one.indicator hA).comp (measurable_const_mul (γ : H))).aemeasurable]
    exact tsum_congr fun γ => (lintegral_indicator_one (measurable_const_mul (γ : H) hA)).symm
  have hR : κ.IsMulRightInvariant := ⟨fun g => by
    ext A hA
    rw [Measure.map_apply (measurable_mul_const g) hA, hκl _ hA, hκl _ (measurable_mul_const g hA),
      ← hlin (fun m => ∑' γ : Γ, A.indicator (1 : H → ENNReal) (γ * m)) _ _ g]
    · refine lintegral_congr fun m => tsum_congr fun γ => ?_
      rw [← mul_assoc]; rfl
    · exact Measurable.ennreal_tsum fun γ => (measurable_one.indicator hA).comp (measurable_const_mul (γ : H))
    · intro δ hδ y
      rw [← (Equiv.mulRight (⟨δ, hδ⟩ : Γ)).tsum_eq fun γ : Γ => A.indicator (1 : H → ENNReal) (γ * y)]
      exact tsum_congr fun γ => by rw [← mul_assoc]; rfl⟩
  have hkey : ∀ D' : Set H, MeasurableSet D' → (∀ x : H, ∃! γ : Γ, γ • x ∈ D') → ∀ S, MeasurableSet S →
      (∀ γ ∈ Γ, ∀ y, γ * y ∈ S ↔ y ∈ S) → κ (S ∩ D') = ν S := by
    intro D' hm hD' S hS hi
    rw [hκa _ (hS.inter hm), ← measure_iUnion _ fun γ : Γ => measurable_const_mul (γ : H) (hS.inter hm)]
    · congr 1
      ext y
      simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_inter_iff]
      exact ⟨fun ⟨γ, h, _⟩ => (hi γ γ.2 y).1 h, fun h =>
        let ⟨γ, h1, _⟩ := hD' y
        ⟨γ, (hi γ γ.2 y).2 h, h1⟩⟩
    · intro γ δ hne
      exact Set.disjoint_left.2 fun y h1 h2 => hne ((hD' y).unique h1.2 h2.2)
  have hK : IsFiniteMeasureOnCompacts κ := ⟨fun K hK => by
    have hF := hfin _ ((hC.prod hK).image (f := fun p : H × H => p.1 * p.2⁻¹) (by fun_prop))
    have hF' := hF.preimage (f := (Subtype.val : Γ → H)) Subtype.val_injective.injOn
    refine (measure_mono (t := ⋃ δ ∈ _, (fun y => ((δ : Γ) : H) * y) ⁻¹' D) fun y hy => ?_).trans_lt
      (measure_biUnion_lt_top hF' fun δ _ => ?_)
    · obtain ⟨δ, h, -⟩ := hD y
      exact Set.mem_biUnion (x := δ) ⟨⟨((δ : H) * y, y), ⟨hDC h, hy⟩, by simp⟩, δ.2⟩ h
    · have := hkey ((fun y => (δ : H) * y) ⁻¹' D) (measurable_const_mul _ hDm) (fun x => by
        obtain ⟨γ, h1, h2⟩ := hD x
        refine ⟨δ⁻¹ * γ, ?_, fun ε hε => ?_⟩
        · show (δ : H) * (((δ : H)⁻¹ * γ) * x) ∈ D
          rw [← mul_assoc, mul_inv_cancel_left]; exact h1
        · rw [← h2 (δ * ε) (by
            show ((δ : H) * ε) * x ∈ D
            rw [mul_assoc]; exact hε), inv_mul_cancel_left]) Set.univ MeasurableSet.univ (by simp)
      rw [Set.univ_inter] at this
      rw [this]; exact measure_lt_top _ _⟩
  have : μ.inv.IsHaarMeasure := {}
  have h := Measure.isMulLeftInvariant_eq_smul κ.inv μ.inv
  set c := κ.inv.haarScalarFactor μ.inv
  have h' : κ = c • μ := by
    have := congrArg Measure.inv h
    rw [Measure.inv_inv] at this
    rw [this]
    conv_rhs => rw [← Measure.inv_inv μ]
    exact Measure.map_smul _ _ _
  refine ⟨c, fun f hf hi => ?_⟩
  have e : ν.map f = (κ.restrict D).map f := by
    ext B hB
    rw [Measure.map_apply hf hB, Measure.map_apply hf hB, Measure.restrict_apply (hf hB),
      hkey D hDm hD _ (hf hB) fun γ hγ y => by simp only [Set.mem_preimage, hi γ hγ y]]
  have e1 := integral_map (μ := ν) hf.aemeasurable (f := id) measurable_id.aestronglyMeasurable
  have e2 := integral_map (μ := κ.restrict D) hf.aemeasurable (f := id) measurable_id.aestronglyMeasurable
  rw [e, e2, h', Measure.restrict_smul, integral_smul_nnreal_measure] at e1
  exact e1.symm
end GlobalTheory.CuspCompare
