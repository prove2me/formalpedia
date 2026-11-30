-- Prove2me | solution 1 for GlobalTheory.ConjStabiliserHaar.conj_map_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:26:10.402308+00:00
-- url     : https://prove2.me/submissions/2b79f2de-21e4-48fc-81d4-a60f225e7b99

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_a3.hex_51.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalUnitaryGroupStabilizersUnimodularFinitePlac
import Definitions.hex_f9.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalUnitaryGroupTuplesTopologicalFacts
import Definitions.hex_7f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardFrameGramDetNeZero
import Definitions.hex_de.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFlagDualBasis
import Definitions.hex_67.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsHaarFrameStabiliserCompatibleFibreStatement
import Definitions.hex_45.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramMapFibreMeasureUnitriangularInvariantStatement
import Definitions.hex_84.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SimilitudeConjPreservesUnitaryHaarAtFinitePlace
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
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
open GlobalTheory GlobalTheory.ConjStabiliserHaar
variable {G X : Type} [Group G] [MulAction G X]
variable [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X]
namespace GlobalTheory.ConjStabiliserHaar
theorem _root_.solution (x0 : X) (hcl : IsClosed (MulAction.stabilizer G x0 : Set G))
    (μG : Measure G) [μG.IsHaarMeasure] [μG.IsMulRightInvariant] (ρ : Measure X)
    (μ1 : Measure (MulAction.stabilizer G x0)) [μ1.IsHaarMeasure]
    (hw : ∀ f : G → ℝ≥0∞, Measurable f → ∀ sec : X → G,
      (∀ y, (∃ g : G, g • x0 = y) → sec y • x0 = y) →
      ∫⁻ g, f g ∂μG = ∫⁻ y, ∫⁻ h', f (sec y * (h' : G)) ∂μ1 ∂ρ)
    (R : X ≃ᵐ X) (hR : ∀ (g : G) (x : X), R (g • x) = g • R x) (hρ : ρ.map R = ρ)
    (s : G) (hs : s • x0 = R x0)
    (h1 : ∀ h ∈ MulAction.stabilizer G x0, s⁻¹ * h * s ∈ MulAction.stabilizer G x0)
    (h2 : ∀ h ∈ MulAction.stabilizer G x0, s * h * s⁻¹ ∈ MulAction.stabilizer G x0) :
    μ1.map (conjInv x0 s h1 h2) = μ1 := by
  haveI : LocallyCompactSpace (MulAction.stabilizer G x0) :=
    hcl.isClosedEmbedding_subtypeVal.locallyCompactSpace
  haveI : SecondCountableTopology (MulAction.stabilizer G x0) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  set e := conjInv x0 s h1 h2 with he
  have hec : Continuous e := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_const.mul continuous_subtype_val).mul continuous_const
  have hes : Continuous e.symm := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_const.mul continuous_subtype_val).mul continuous_const
  haveI : (μ1.map e).IsHaarMeasure := e.isHaarMeasure_map μ1 hec hes
  have hc : μ1.map e = Measure.haarScalarFactor (μ1.map e) μ1 • μ1 :=
    Measure.isMulLeftInvariant_eq_smul _ _
  set c : NNReal := Measure.haarScalarFactor (μ1.map e) μ1 with hcdef

  classical
  let sec : X → G := fun y => if h : ∃ g : G, g • x0 = y then h.choose else 1
  have hsec : ∀ y, (∃ g : G, g • x0 = y) → sec y • x0 = y := by
    intro y h
    simp only [sec, dif_pos h]
    exact h.choose_spec
  have horb : ∀ y, (∃ g : G, g • x0 = y) → ∃ g : G, g • x0 = R.symm y := by
    rintro y ⟨g, rfl⟩
    refine ⟨g * s⁻¹, ?_⟩
    apply R.injective
    rw [MeasurableEquiv.apply_symm_apply, hR, mul_smul, ← hs, inv_smul_smul]
  let sec' : X → G := fun y => sec (R.symm y) * s
  have hsec' : ∀ y, (∃ g : G, g • x0 = y) → sec' y • x0 = y := by
    intro y hy
    simp only [sec', mul_smul]
    rw [hs, ← hR, hsec _ (horb y hy), MeasurableEquiv.apply_symm_apply]
  have key : ∀ f : G → ℝ≥0∞, Measurable f → ∫⁻ g, f g ∂μG = c * ∫⁻ g, f g ∂μG := by
    intro f hf
    have hfs : Measurable (fun g => f (g * s)) := hf.comp (measurable_mul_const s)
    have hA : ∫⁻ g, f (g * s) ∂μG = ∫⁻ g, f g ∂μG := lintegral_mul_right_eq_self f s
    have hB := hw _ hfs sec hsec
    have hC := hw f hf sec' hsec'
    have hinner : ∀ y, ∫⁻ h' : MulAction.stabilizer G x0, f (sec y * (h' : G) * s) ∂μ1 =
        c * ∫⁻ h' : MulAction.stabilizer G x0, f (sec y * s * (h' : G)) ∂μ1 := by
      intro y
      have hm : Measurable (fun h' : MulAction.stabilizer G x0 => f (sec y * s * (h' : G))) :=
        hf.comp ((measurable_const_mul _).comp measurable_subtype_coe)
      have h3 : ∫⁻ h', f (sec y * s * (h' : G)) ∂(μ1.map e) =
          ∫⁻ h' : MulAction.stabilizer G x0, f (sec y * (h' : G) * s) ∂μ1 := by
        rw [lintegral_map hm hec.measurable]
        refine lintegral_congr fun h => ?_
        congr 1
        show sec y * s * (s⁻¹ * (h : G) * s) = _
        group
      rw [← h3, hc, lintegral_smul_measure]
      rfl
    have hD : ∫⁻ y, ∫⁻ h' : MulAction.stabilizer G x0, f (sec' y * (h' : G)) ∂μ1 ∂ρ =
        ∫⁻ y, ∫⁻ h' : MulAction.stabilizer G x0, f (sec y * s * (h' : G)) ∂μ1 ∂ρ := by
      conv_lhs => rw [← hρ]
      rw [lintegral_map_equiv]
      simp only [sec', MeasurableEquiv.symm_apply_apply]
    calc ∫⁻ g, f g ∂μG = ∫⁻ g, f (g * s) ∂μG := hA.symm
      _ = ∫⁻ y, ∫⁻ h' : MulAction.stabilizer G x0, f (sec y * (h' : G) * s) ∂μ1 ∂ρ := hB
      _ = ∫⁻ y, c * ∫⁻ h' : MulAction.stabilizer G x0, f (sec y * s * (h' : G)) ∂μ1 ∂ρ := by
          simp only [hinner]
      _ = c * ∫⁻ y, ∫⁻ h' : MulAction.stabilizer G x0, f (sec y * s * (h' : G)) ∂μ1 ∂ρ :=
          lintegral_const_mul' _ _ ENNReal.coe_ne_top
      _ = c * ∫⁻ g, f g ∂μG := by rw [hC, hD]
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : G)
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have h4 := key (K.indicator 1) (measurable_one.indicator hKm)
  rw [lintegral_indicator_one hKm] at h4
  have hpos : μG K ≠ 0 := (Measure.measure_pos_of_mem_nhds μG hK1).ne'
  have hfin : μG K ≠ ∞ := hK.measure_lt_top.ne
  have hc1 : (c : ℝ≥0∞) = 1 := by
    have h5 : (1 : ℝ≥0∞) * μG K = c * μG K := by rw [one_mul]; exact h4
    exact ((ENNReal.mul_left_inj hpos hfin).1 h5).symm
  have hc2 : c = 1 := by exact_mod_cast hc1
  rw [hc, hc2, one_smul]
end GlobalTheory.ConjStabiliserHaar
