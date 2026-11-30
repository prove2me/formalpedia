-- Prove2me | solution 1 for GlobalTheory.HaarSectionProd.haar_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:57:03.791141+00:00
-- url     : https://prove2.me/submissions/ac2d5436-d804-48da-882b-286887e23584

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_01.hex_2a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_Closed
import Definitions.hex_b6.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousUnitriangularSectionStatement
import Definitions.hex_de.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFlagDualBasis
import Definitions.hex_f9.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalUnitaryGroupTuplesTopologicalFacts
import Definitions.hex_95.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NilpotentOfStrict
import Definitions.hex_7b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarFrameStabilizerLocalFixerSectionProduct
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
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
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.HaarSectionProd
namespace GlobalTheory.HaarSectionProd
theorem _root_.solution {G U : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
    [TopologicalSpace U] [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]
    {S0 S : Subgroup G} (hS0cl : IsClosed (S0 : Set G)) (hS0S : S0 ≤ S) (t0 : U → G)
    (ht0c : Continuous t0) (ht0S : ∀ x, t0 x ∈ S) (ν : S → U) (hνc : Continuous ν)
    (hνt : ∀ s : S, ∀ s0 ∈ S0, ∀ x, (s : G) = s0 * t0 x → ν s = x)
    (hsec : ∀ s : S, (s : G) * (t0 (ν s))⁻¹ ∈ S0)
    (μ0 : Measure S0) [μ0.IsHaarMeasure]
    (hconj : ∀ s ∈ S, ∀ f : G → ℝ≥0∞, Measurable f →
      ∫⁻ h, f (s * (h : G) * s⁻¹) ∂μ0 = ∫⁻ h, f (h : G) ∂μ0)
    (μU : Measure U) [SigmaFinite μU] [μU.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μU]
    (hshift : ∀ s ∈ S, ∃ φ : U → U, Measurable φ ∧ μU.map φ = μU ∧
      ∀ x, s * t0 x * (t0 (φ x))⁻¹ ∈ S0) :
    ∃ μS : Measure S, μS.IsHaarMeasure ∧ ∀ h : G → ℝ≥0∞, Measurable h → ∀ t : U → G,
      (∀ x, t x * (t0 x)⁻¹ ∈ S0) →
      ∫⁻ s, h s ∂(μS.map Subtype.val) = ∫⁻ x, ∫⁻ s0, h ((s0 : G) * t x) ∂μ0 ∂μU := by
  haveI : LocallyCompactSpace S0 := hS0cl.isClosedEmbedding_subtypeVal.locallyCompactSpace
  haveI : SecondCountableTopology S0 := TopologicalSpace.Subtype.secondCountableTopology _
  haveI : SigmaCompactSpace S0 := inferInstance
  haveI : SigmaFinite μ0 := inferInstance
  set e := prodHomeo hS0S t0 ht0c ht0S ν hνc hνt hsec with he
  have he_m : Measurable e := e.continuous.measurable
  set μS : Measure S := (μ0.prod μU).map e with hμS
  have hright : ∀ c ∈ S0, ∀ f : G → ℝ≥0∞, Measurable f →
      ∫⁻ s0, f ((s0 : G) * c) ∂μ0 = ∫⁻ s0, f (s0 : G) ∂μ0 := by
    intro c hc f hf
    have h1 := hconj c⁻¹ (S.inv_mem (hS0S hc)) (fun y => f (c * y)) (hf.comp (measurable_const_mul c))
    simp only [inv_inv, mul_assoc, mul_inv_cancel_left] at h1
    rw [h1]
    exact lintegral_mul_left_eq_self (fun h : S0 => f (h : G)) ⟨c, hc⟩
  have hkey : ∀ f : G → ℝ≥0∞, Measurable f →
      ∫⁻ s, f s ∂(μS.map Subtype.val) = ∫⁻ x, ∫⁻ s0, f ((s0 : G) * t0 x) ∂μ0 ∂μU := by
    intro f hf
    have hfv : Measurable (fun k : S => f (k : G)) := hf.comp measurable_subtype_coe
    rw [lintegral_map hf measurable_subtype_coe, hμS, lintegral_map hfv he_m,
      lintegral_prod_symm (fun p => f (e p : G)) (hfv.comp he_m).aemeasurable]
    rfl
  have hleft : ∀ g ∈ S, ∀ f : G → ℝ≥0∞, Measurable f →
      ∫⁻ x, ∫⁻ s0, f (g * ((s0 : G) * t0 x)) ∂μ0 ∂μU = ∫⁻ x, ∫⁻ s0, f ((s0 : G) * t0 x) ∂μ0 ∂μU := by
    intro g hg f hf
    obtain ⟨φ, hφm, hφ, hφS⟩ := hshift g hg
    have hGm : Measurable (fun y => ∫⁻ s0, f ((s0 : G) * t0 y) ∂μ0) := by
      have : Measurable (fun p : S0 × U => f ((p.1 : G) * t0 p.2)) :=
        hf.comp ((continuous_subtype_val.comp continuous_fst).mul (ht0c.comp continuous_snd)).measurable
      exact this.lintegral_prod_left'
    have hin : ∀ x, ∫⁻ s0, f (g * ((s0 : G) * t0 x)) ∂μ0 = ∫⁻ s0, f ((s0 : G) * t0 (φ x)) ∂μ0 := by
      intro x
      set c := g * t0 x * (t0 (φ x))⁻¹ with hcdef
      have hc : c ∈ S0 := hφS x
      have e1 : ∀ s0 : G, g * (s0 * t0 x) = g * s0 * g⁻¹ * (c * t0 (φ x)) := by
        intro s0; rw [hcdef]; group
      simp_rw [e1]
      have h2 := hconj g hg (fun y => f (y * (c * t0 (φ x)))) (hf.comp (measurable_mul_const _))
      rw [h2]
      have h3 := hright c hc (fun y => f (y * t0 (φ x))) (hf.comp (measurable_mul_const _))
      simpa only [mul_assoc] using h3
    simp_rw [hin]
    rw [← lintegral_map hGm hφm, hφ]
  have hinv : μS.IsMulLeftInvariant := by
    refine ⟨fun k0 => ?_⟩
    ext A hA
    rw [Measure.map_apply (measurable_const_mul k0) hA]
    obtain ⟨B, hB, rfl⟩ := hA
    have hB' : MeasurableSet ((fun y : G => (k0 : G) * y) ⁻¹' B) := measurable_const_mul _ hB
    have e1 : μS ((fun k => k0 * k) ⁻¹' (Subtype.val ⁻¹' B)) =
        (μS.map Subtype.val) ((fun y : G => (k0 : G) * y) ⁻¹' B) := by
      rw [Measure.map_apply measurable_subtype_coe hB']; rfl
    have e2 : μS (Subtype.val ⁻¹' B) = (μS.map Subtype.val) B := by
      rw [Measure.map_apply measurable_subtype_coe hB]
    rw [e1, e2, ← lintegral_indicator_one hB', ← lintegral_indicator_one hB,
      hkey _ (measurable_one.indicator hB'), hkey _ (measurable_one.indicator hB)]
    have hz : ∀ z, ((fun y : G => (k0 : G) * y) ⁻¹' B).indicator (1 : G → ℝ≥0∞) z =
        B.indicator 1 ((k0 : G) * z) := fun z => by
      by_cases hz : (k0 : G) * z ∈ B <;> simp [Set.indicator, hz]
    simp_rw [hz]
    exact hleft k0 k0.2 _ (measurable_one.indicator hB)
  have hfin : IsFiniteMeasureOnCompacts μS := Measure.IsFiniteMeasureOnCompacts.map _ e
  have hopen : μS.IsOpenPosMeasure := e.continuous.isOpenPosMeasure_map e.surjective
  have hHaar : μS.IsHaarMeasure := by
    haveI := hfin; haveI := hinv; haveI := hopen
    exact ⟨⟩
  refine ⟨μS, hHaar, ?_⟩
  intro h hh t ht
  rw [hkey h hh]
  congr 1
  funext x
  have h4 := hright _ (ht x) (fun y => h (y * t0 x)) (hh.comp (measurable_mul_const _))
  simp only [mul_assoc, inv_mul_cancel, mul_one] at h4
  exact h4.symm
end GlobalTheory.HaarSectionProd
