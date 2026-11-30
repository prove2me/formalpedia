-- Prove2me | solution 1 for GlobalTheory.Amp.AbsSide.abs_side
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:42:50.120534+00:00
-- url     : https://prove2.me/submissions/24bca6b3-8a16-46a7-a3e9-bfb29c2a805a

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsFolnerUWset
import Definitions.hex_3f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularBesselSubgroupsUWNStatement
import Definitions.hex_f5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TailMassLeOfMajorantLengthMomentBoundStatement
import Definitions.hex_48.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CutoffComputesBesselQuotientIntegral
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousOnMajorantFlagLengths
import Definitions.hex_2e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MajorantFlagLengthsInvarianceTorusPositivity
import Definitions.hex_ee.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselUnipotentMulVecMiddleVec
import Definitions.hex_61.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormRootMeasureHaarUnimodularStatement
import Definitions.hex_72.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeOneSideUnfoldingStatement
import Definitions.hex_84.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FibreVolumeTwoFlagsGeneralPositionStatement
import Definitions.hex_0c.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoFlagsGramNumberAndFibreSetsMeasurableStatement
import Definitions.hex_48.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplificationAbsoluteSidePieceBound
import Theorems.hex_a0.hex_cf.Thm_GlobalTheory_Amp_AbsSide_measurableSet_grp
import Theorems.hex_05.hex_87.Thm_GlobalTheory_Amp_AbsSide_measurable_indicator_grp
import Theorems.hex_66.hex_45.Thm_GlobalTheory_Amp_AbsSide_mul_mem
import Theorems.hex_4c.hex_68.Thm_GlobalTheory_Amp_AbsSide_continuousOn_sq
import Theorems.hex_68.hex_4f.Thm_GlobalTheory_Amp_AbsSide_quot_conc
import Theorems.hex_be.hex_13.Thm_GlobalTheory_Amp_AbsSide_null_of_fibres
import Theorems.hex_03.hex_71.Thm_GlobalTheory_Amp_AbsSide_N_sub_S
import Theorems.hex_82.hex_78.Thm_GlobalTheory_Amp_AbsSide_Sg_inv
import Theorems.hex_de.hex_04.Thm_GlobalTheory_Amp_AbsSide_Eset_inv
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_58.hex_8e.Thm_GlobalTheory_Amp_CutQuot_cut_quotient
import Theorems.hex_40.hex_6d.Thm_GlobalTheory_Amp_FibreVolumeGen_N_sub_S
import Theorems.hex_91.hex_0a.Thm_GlobalTheory_Amp_LenCont_lA_Sg_continuousOn
import Theorems.hex_bd.hex_ee.Thm_GlobalTheory_Amp_NfOff_N_sub_S
import Theorems.hex_a0.hex_e4.Thm_GlobalTheory_Amp_OnePiece_continuousOn_sq
import Theorems.hex_63.hex_fa.Thm_GlobalTheory_Amp_OnePiece_measurableSet_grp
import Theorems.hex_c9.hex_39.Thm_GlobalTheory_Amp_OnePiece_measurable_indicator_grp
import Theorems.hex_e7.hex_ee.Thm_GlobalTheory_Amp_YInv_N_sub_S
import Theorems.hex_f7.hex_dd.Thm_GlobalTheory_Amp_YInv_mul_mem
import Theorems.hex_d2.hex_71.Thm_GlobalTheory_Amp_YInv_yv_invariant
import Theorems.hex_0d.hex_01.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_param_cloud
import Theorems.hex_ab.hex_ab.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_param_node
import Theorems.hex_06.hex_c1.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_sign_cloud
import Theorems.hex_a3.hex_82.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_sign_node
import Theorems.hex_1e.hex_75.Thm_GlobalTheory_SgInf_isClosedSub_Sset
import Theorems.hex_01.hex_b6.Thm_GlobalTheory_SgInf_isClosedSub_UWset
import Theorems.hex_79.hex_87.Thm_GlobalTheory_T_amplitude_one_side_unfolding
import Theorems.hex_99.hex_2d.Thm_GlobalTheory_T_fibreVolume_twoFlags_generalPosition
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_T_normalFormRootMeasure_haar_unimodular
import Theorems.hex_18.hex_e2.Thm_GlobalTheory_T_tail_mass_le_of_majorantLengthMomentBound
import Theorems.hex_b8.hex_a2.Thm_GlobalTheory_T_twoFlagsGramNumber_and_fibre_sets_measurable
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
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.param_cloud
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.param_node
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.sign_cloud
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.sign_node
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
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.AbsSide
variable {k r : ℕ}
namespace GlobalTheory.Amp.AbsSide
theorem _root_.solution : ∀ (k r : ℕ) {Wq : Type} [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (z z' : (Fin (2 * r + k + 1) → ℂ)) (π' : Mat k r → (Wq →L[ℂ] Wq)) (ψ' : Mat k r → ℂ) (μG μW' νS' μR νR : Measure (Mt k r)) (Φ' : Mat k r → Wq) (γ : Mat k r) (c κ s H₁ De : ℝ) (q : ℕ), 1 ≤ r → 2 * r + 6 ≤ k → 0 < κ → 0 < s → 1 ≤ H₁ → OneSide z' π' ψ' μG μW' (ENNReal.ofReal κ • lebN k r) νS' Φ' c → MomBd z' νS' Φ' q H₁ → TwoFl k r z z' γ → DeOK k r z z' γ De → NormR k r γ s μR → IsQuotMeas μG μR νR → νR {x | Matrix.of x ∉ GG k r ∨ Yv k r z z' γ (Matrix.of x) = 0} = 0 ∧ ∀ w : Wq, ‖w‖ = 1 → ∀ (i : ℕ) (R₀ y : ℝ), 1 ≤ R₀ → 0 < y → ∫⁻ x in Eset k r z z' γ R₀ y ∩ {x | i = 0 ∨ 2 ^ i * H₁ / 2 < Sg k r z' (Matrix.of x)}, ENNReal.ofReal (‖⟪w, Φ' (Matrix.of x)⟫_ℂ‖ ^ 2) ∂νR ≤ ENNReal.ofReal (κ / s * fibVol k r R₀ De y * ((r + 1) * 4 ^ q * ((2 ^ i : ℝ) ^ (2 * q))⁻¹) * c) := by
  intro k r Wq _ _ _ z z' π' ψ' μG μW' νS' μR νR Φ' γ c κ s H₁ De q hr hk hκ hs hH hO hM hF hD hR hQ
  have hO' := hO
  obtain ⟨hz', hT', hnt, hU, -, hG, hW, hW1, hN, hq, hψ, hE, hΦ, hc, hl2⟩ := hO'
  have hz := hF.1
  have hγ : γ ∈ GG k r := hF.2.2.2.2.1
  obtain ⟨hRc, hRh, hRu, -⟩ := GlobalTheory.T.normalFormRootMeasure_haar_unimodular k r γ s μR hs hR
  obtain ⟨-, hnull, φ, hφ, hcut⟩ := GlobalTheory.Amp.CutQuot.cut_quotient k r _ μG μR νR hRc hG hRh hRu hQ
  have hP := GlobalTheory.T.fibreVolume_twoFlags_generalPosition k r z z' γ De s μR hr hk hF hD hs hR
  obtain ⟨hYm, hEm⟩ := GlobalTheory.T.twoFlagsGramNumber_and_fibre_sets_measurable k r z z' γ hγ
  refine ⟨?_, ?_⟩
  · have hAm : MeasurableSet {x : Mt k r | Matrix.of x ∉ GG k r ∨ Yv k r z z' γ (Matrix.of x) = 0} := by
      convert hYm (measurableSet_singleton 0) using 1
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff, Set.indicator_apply_eq_zero]
      tauto
    refine hnull _ hAm (fun ρ hρ x hx => ?_) (null_of_fibres hz' hT' hG hW hW1 hN hq hAm fun g hg => ?_)
    · have h3 := (GlobalTheory.Amp.YInv.yv_invariant k r z z' γ hz hz' hγ _ hx).2.2 ρ hρ
      have h4 : ρ * Matrix.of x ∈ GG k r := mul_mem hρ.1.1 hx
      show (ρ * Matrix.of x ∉ GG k r ∨ Yv k r z z' γ (ρ * Matrix.of x) = 0) ↔
        (Matrix.of x ∉ GG k r ∨ Yv k r z z' γ (Matrix.of x) = 0)
      rw [h3]
      simp only [h4, hx]
    · have h2 : (ENNReal.ofReal κ • lebN k r) {n | Yv k r z z' γ (Matrix.of n * g) = 0} = 0 := by
        rw [Measure.smul_apply, (hP g hg).1, smul_zero]
      refine measure_mono_null (fun n hn => ?_) (measure_union_null hN.2.2.1 h2)
      rcases hn with hn | hn
      · exact Or.inl fun h => hn (mul_mem h.1 hg)
      · exact Or.inr hn
  intro w hw i R₀ y hR₀ hy
  set E := Eset k r z z' γ R₀ y with hEdef
  set Q : Set (Mt k r) :=
    {x | Matrix.of x ∈ GG k r ∧ (i = 0 ∨ 2 ^ i * H₁ / 2 < Sg k r z' (Matrix.of x))} with hQdef
  have hQm : MeasurableSet Q := by
    have h1 := measurable_indicator_grp (GlobalTheory.Amp.LenCont.lA_Sg_continuousOn k r z').2
    have h2 := measurableSet_grp.inter ((MeasurableSet.const (i = 0)).union
      (h1 (measurableSet_Ioi (a := 2 ^ i * H₁ / 2))))
    convert h2 using 1
    ext x
    by_cases hx : Matrix.of x ∈ GG k r
    · have : x ∈ {x : Mt k r | Matrix.of x ∈ GG k r} := hx
      simp only [hQdef, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_union, Set.mem_preimage, Set.mem_Ioi,
        Set.indicator_of_mem this]
    · simp only [hQdef, Set.mem_setOf_eq, Set.mem_inter_iff, hx, false_and]
  have hQS : ∀ s ∈ Sset k r z', ∀ x, Matrix.of x ∈ GG k r → (lmulM s x ∈ Q ↔ x ∈ Q) := by
    intro s hs x hx
    have h4 : s * Matrix.of x ∈ GG k r := mul_mem ((isClosedSub_Sset hz' hT').1 hs) hx
    show (s * Matrix.of x ∈ GG k r ∧ (i = 0 ∨ 2 ^ i * H₁ / 2 < Sg k r z' (s * Matrix.of x))) ↔
      (Matrix.of x ∈ GG k r ∧ (i = 0 ∨ 2 ^ i * H₁ / 2 < Sg k r z' (Matrix.of x)))
    rw [Sg_inv hz' hs hx]
    simp only [h4, hx]
  have hEQ : E ∩ {x | i = 0 ∨ 2 ^ i * H₁ / 2 < Sg k r z' (Matrix.of x)} = E ∩ Q :=
    Set.ext fun x => ⟨fun h => ⟨h.1, h.1.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have hEQm : MeasurableSet (E ∩ Q) := (hEm R₀ y).inter hQm
  set a : Mt k r → ℝ≥0∞ := ({x : Mt k r | Matrix.of x ∈ GG k r}).indicator
    fun x => (‖⟪w, Φ' (Matrix.of x)⟫_ℂ‖₊ : ℝ≥0∞) ^ 2 with ha
  have ham : Measurable a :=
    measurable_indicator_grp (f := fun x => (‖⟪w, Φ' x⟫_ℂ‖₊ : ℝ≥0∞) ^ 2)
      (continuousOn_sq (ContinuousOn.inner continuousOn_const hΦ))
  have haG : ∀ x : Mt k r, Matrix.of x ∈ GG k r → a x = (‖⟪w, Φ' (Matrix.of x)⟫_ℂ‖₊ : ℝ≥0∞) ^ 2 :=
    fun x hx => Set.indicator_of_mem (s := {x : Mt k r | Matrix.of x ∈ GG k r}) hx _
  have hinv : ∀ ρ ∈ Rset k r γ, ∀ x, Matrix.of x ∈ GG k r →
      (E ∩ Q).indicator a (lmulM ρ x) = (E ∩ Q).indicator a x := by
    intro ρ hρ x hx
    have h1 : lmulM ρ x ∈ E ∩ Q ↔ x ∈ E ∩ Q :=
      and_congr (Eset_inv hz hz' hγ hρ hx R₀ y) (hQS ρ (N_sub_S z' hρ.1) x hx)
    by_cases h : x ∈ E ∩ Q
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (h1.2 h), haG x hx, haG (lmulM ρ x) (mul_mem hρ.1.1 hx)]
      have h2 := hE 1 (isClosedSub_UWset z').2.2.1 ρ hρ.1 _ hx
      rw [Matrix.one_mul, hU.1.1] at h2
      have hψ' : ‖ψ' ρ‖₊ = 1 := NNReal.eq (hψ ρ hρ.1)
      show (‖⟪w, Φ' (ρ * Matrix.of x)⟫_ℂ‖₊ : ℝ≥0∞) ^ 2 = _
      rw [h2, inner_smul_right, nnnorm_mul, hψ', one_mul]
      rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h (h1.1 h')]
  have hfm : Measurable fun x => φ x * E.indicator 1 x := hφ.1.mul (measurable_one.indicator (hEm R₀ y))
  have hpiece := GlobalTheory.T.amplitude_one_side_unfolding k r z' π' ψ' μG μW' _ νS' Φ' c hO (fun x => φ x * E.indicator 1 x) Q
    (ENNReal.ofReal κ * ENNReal.ofReal (fibVol k r R₀ De y / s)) hfm hQm hQS (fun g hg => by
      rw [lintegral_smul_measure, smul_eq_mul]
      exact mul_le_mul_right ((hP g hg).2 φ hφ R₀ y hR₀ hy) _) w hw
  have hcheb := GlobalTheory.T.tail_mass_le_of_majorantLengthMomentBound k r z' νS' Φ' q H₁ hH (quot_conc hG hW hW1 hN hq) hΦ hM i
  have hd : (0 : ℝ) < Module.finrank ℂ Wq := by exact_mod_cast Module.finrank_pos
  have hV : 0 ≤ fibVol k r R₀ De y := by
    have := hD.1
    unfold fibVol
    positivity
  rw [hEQ]
  calc ∫⁻ x in E ∩ Q, ENNReal.ofReal (‖⟪w, Φ' (Matrix.of x)⟫_ℂ‖ ^ 2) ∂νR
      = ∫⁻ x, (E ∩ Q).indicator a x ∂νR := by
        rw [lintegral_indicator hEQm]
        refine setLIntegral_congr_fun hEQm fun x hx => ?_
        rw [haG x hx.2.1, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
        rfl
    _ = ∫⁻ x, φ x * (E ∩ Q).indicator a x ∂μG := hcut _ (ham.indicator hEQm) hinv
    _ = ∫⁻ x in Q, φ x * E.indicator 1 x * (‖⟪w, Φ' (Matrix.of x)⟫_ℂ‖₊ : ℝ≥0∞) ^ 2 ∂μG := by
        rw [← lintegral_indicator hQm]
        refine lintegral_congr fun x => ?_
        by_cases h1 : x ∈ Q
        · rw [Set.indicator_of_mem h1]
          by_cases h2 : x ∈ E
          · rw [Set.indicator_of_mem (Set.mem_inter h2 h1), Set.indicator_of_mem h2, haG x h1.1, Pi.one_apply, mul_one]
          · rw [Set.indicator_of_notMem (fun h => h2 h.1), Set.indicator_of_notMem h2, mul_zero, zero_mul]
        · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (fun h => h1 h.2), mul_zero]
    _ ≤ _ := hpiece
    _ ≤ _ := mul_le_mul_right hcheb _
    _ = _ := by
        rw [hl2, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hd, ← ENNReal.ofReal_mul hκ.le,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
end GlobalTheory.Amp.AbsSide
