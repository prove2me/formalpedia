-- Prove2me | solution 2 for GlobalTheory.ThetaAllChar.schur
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:21:41.726853+00:00
-- url     : https://prove2.me/submissions/dbcf5fb2-1a29-42ae-84f9-acd27891a9fd

import Mathlib
import Definitions.hex_ec.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtAndIsTheta
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_c1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDescendPeriodicTrig
import Definitions.hex_72.hex_31.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierCoeffMulCharConvAndHasDerivAt
import Definitions.hex_c1.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanPeriodicIndepOfCovolumeOne
import Definitions.hex_86.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SetIntegralPosOfPeriodicNonneg
import Definitions.hex_04.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AeZeroOfSmall
import Theorems.hex_00.hex_13.Thm_GlobalTheory_ThetaAllChar_chiR_laws
import Theorems.hex_4f.hex_94.Thm_GlobalTheory_ThetaAllChar_isTheta_sum
import Theorems.hex_67.hex_2c.Thm_GlobalTheory_ThetaAllChar_lintegral_sq_le
import Theorems.hex_5f.hex_20.Thm_GlobalTheory_ThetaAllChar_ae_zero_of_small
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_84.hex_a7.Thm_GlobalTheory_AdLat_Translate_exists_bound
import Theorems.hex_55.hex_cc.Thm_GlobalTheory_AdelicMatrixLattice_lattice
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_a6.hex_13.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RealDirectionThetaNonzero_heisO_apply_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_fc.hex_6c.Thm_GlobalTheory_ThetaAllChar_exists_bound
import Theorems.hex_99.hex_df.Thm_GlobalTheory_ThetaAllChar_exists_theta_zero_ne
import Theorems.hex_ae.hex_93.Thm_GlobalTheory_ThetaAllChar_heisO_rat
import Theorems.hex_be.hex_71.Thm_GlobalTheory_ThetaAllChar_isExpChar_of_isCharAF
import Theorems.hex_cf.hex_cc.Thm_GlobalTheory_ThetaAllChar_isTheta_chi
import Theorems.hex_3d.hex_58.Thm_GlobalTheory_ThetaAllChar_isTheta_heis
import Theorems.hex_c9.hex_59.Thm_GlobalTheory_ThetaAllChar_isTheta_mul_star
import Theorems.hex_86.hex_9a.Thm_GlobalTheory_ThetaAllChar_isTheta_one_mul
import Theorems.hex_bd.hex_0a.Thm_GlobalTheory_ThetaAllChar_periodic_of_one
import Theorems.hex_35.hex_21.Thm_GlobalTheory_WeilVacMove_eq_zero_of_ae_fundamentalDomain
import Theorems.hex_d5.hex_aa.Thm_GlobalTheory_WeilVacMove_exists_bound
import Theorems.hex_f7.hex_01.Thm_GlobalTheory_WeilVacMove_isTheta_smul
import Theorems.hex_9e.hex_0f.Thm_GlobalTheory_WeilVacMove_isTheta_sub
import Theorems.hex_e6.hex_e3.Thm_GlobalTheory_meanSquare_addFundamentalDomain_of_cocompact
import Theorems.hex_6c.hex_7b.Thm_GlobalTheory_trigPoly_dense_periodic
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
import Theorems.hex_55.hex_2a.Thm_P2M_GlobalTheory_ThetaAllChar_norm_periodic__663210bc16d5
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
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
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open scoped TensorProduct ContDiff Topology NNReal ENNReal
open GlobalTheory GlobalTheory.ThetaAllChar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.WeilVacMove GlobalTheory.IndefiniteRowSideFullHecke.RealDirectionThetaNonzero
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
namespace GlobalTheory.ThetaAllChar
theorem _root_.solution (hψ : IsCharAF D.host.F ψ) (S T : HSp D) : Schur ψ S T := by
  intro μ 𝓕 hμ h𝓕 A hAθ hAc hAb
  obtain ⟨C, hC⟩ := hAb
  have hE := isExpChar_of_isCharAF hψ
  have hn := hE.2.1
  have : μ.IsAddHaarMeasure := hμ
  obtain ⟨h1, h2, h3, h4, h5, K, hK, hcov⟩ := GlobalTheory.AdelicMatrixLattice.lattice D T S
  have := h1
  have := h2
  have := h3
  have := h4
  have := h5
  have : BorelSpace (WO S T) := ⟨rfl⟩
  obtain ⟨hχc, hχadd, hχadd', hχ0, hχn, hχker⟩ := chiR_laws (S := S) (T := T) hψ
  have hfin : μ 𝓕 ≠ ⊤ := by
    obtain ⟨N, hN⟩ := (GlobalTheory.meanSquare_addFundamentalDomain_of_cocompact (WO S T) (ratL T S) K hK hcov).2
      (fun _ => (1 : ℂ)) continuous_const (fun _ _ _ => rfl)
    exact (hN μ 𝓕 hμ h𝓕).2.1

  have hmulχ : ∀ γ ∈ ratL T S, ∀ g, IsThetaFunO ψ S T g → A (chi ψ S T γ * g) = chi ψ S T γ * A g := by
    intro γ hγ g hg
    rw [← heisO_rat hγ hg, ← heisO_rat hγ (hAθ g hg)]
    exact hAc _ g hg
  have htp : ∀ (s : Finset (ratL T S)) (c : ratL T S → ℂ) g, IsThetaFunO ψ S T g →
      A ((∑ a ∈ s, c a • chiR ψ S T a) * g) = (∑ a ∈ s, c a • chiR ψ S T a) * A g := by
    intro s c g hg
    rw [Finset.sum_mul, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_mul_assoc, smul_mul_assoc, map_smul]
    congr 1
    exact hmulχ a a.2 g hg

  have hcomm : ∀ Φ, IsThetaFunO 1 S T Φ → ∀ g, IsThetaFunO ψ S T g → A (Φ * g) = Φ * A g := by
    intro Φ hΦ g hg
    have hAg := hAθ g hg
    obtain ⟨Bg, hBg0, hBg⟩ := exists_bound hn hg
    obtain ⟨Ba, hBa0, hBa⟩ := exists_bound hn hAg
    have hh : IsThetaFunO ψ S T (A (Φ * g) - Φ * A g) :=
      isTheta_sub (hAθ _ (isTheta_one_mul hΦ hg)) (isTheta_one_mul hΦ hAg)
    have hae : ∀ᵐ w ∂μ.restrict 𝓕, (A (Φ * g) - Φ * A g) w = 0 := by
      refine ae_zero_of_small (μ.restrict 𝓕) (M := (C : ℝ≥0∞) * (ENNReal.ofReal (Bg ^ 2) * μ 𝓕))
        (N := ENNReal.ofReal (Ba ^ 2) * μ 𝓕) hh.cont.measurable ?_ ?_ ?_
      · exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
      · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
      intro ε hε
      obtain ⟨s, c, happ⟩ := GlobalTheory.trigPoly_dense_periodic (WO S T) (ratL T S) K hK hcov (ratL T S) (chiR ψ S T)
        hχc hχadd hχadd' hχ0 hχn hχker Φ hΦ.cont (periodic_of_one hΦ) ε hε
      obtain ⟨P, hPdef⟩ : ∃ P : WO S T → ℂ, P = ∑ a ∈ s, c a • chiR ψ S T a := ⟨_, rfl⟩
      have hPθ : IsThetaFunO 1 S T P := by
        rw [hPdef]
        exact isTheta_sum s _ fun a _ => isTheta_smul _ (isTheta_chi hψ a.2)
      have hPA : A (P * g) = P * A g := by
        rw [hPdef]
        exact htp s c g hg
      have hPapp : ∀ x, ‖(Φ - P) x‖ ≤ ε := by
        intro x
        rw [hPdef]
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using happ x
      have hDθ : IsThetaFunO 1 S T (Φ - P) := isTheta_sub hΦ hPθ
      refine ⟨A ((Φ - P) * g), (Φ - P) * A g, (hAθ _ (isTheta_one_mul hDθ hg)).cont.measurable, ?_, ?_, ?_⟩
      · rw [sub_mul, sub_mul, map_sub, hPA]
        abel
      · calc ∫⁻ w, ‖A ((Φ - P) * g) w‖ₑ ^ 2 ∂μ.restrict 𝓕
            ≤ (C : ℝ≥0∞) * ∫⁻ w, ‖((Φ - P) * g) w‖ₑ ^ 2 ∂μ.restrict 𝓕 := hC _ (isTheta_one_mul hDθ hg)
          _ ≤ (C : ℝ≥0∞) * (ENNReal.ofReal (ε ^ 2) * (ENNReal.ofReal (Bg ^ 2) * (μ.restrict 𝓕) Set.univ)) := by
              gcongr
              refine lintegral_sq_le _ fun w => ?_
              rw [Pi.mul_apply, norm_mul]
              exact mul_le_mul (hPapp w) (hBg w) (norm_nonneg _) hε.le
          _ = ENNReal.ofReal (ε ^ 2) * ((C : ℝ≥0∞) * (ENNReal.ofReal (Bg ^ 2) * μ 𝓕)) := by
              rw [Measure.restrict_apply_univ]
              ring
      · calc ∫⁻ w, ‖((Φ - P) * A g) w‖ₑ ^ 2 ∂μ.restrict 𝓕
            ≤ ENNReal.ofReal (ε ^ 2) * (ENNReal.ofReal (Ba ^ 2) * (μ.restrict 𝓕) Set.univ) := by
              refine lintegral_sq_le _ fun w => ?_
              rw [Pi.mul_apply, norm_mul]
              exact mul_le_mul (hPapp w) (hBa w) (norm_nonneg _) hε.le
          _ = ENNReal.ofReal (ε ^ 2) * (ENNReal.ofReal (Ba ^ 2) * μ 𝓕) := by
              rw [Measure.restrict_apply_univ]
    have hz := GlobalTheory.WeilVacMove.eq_zero_of_ae_fundamentalDomain (ratL T S) μ 𝓕 h𝓕 _ hh.cont
      (norm_periodic' hn hh) hae
    exact sub_eq_zero.1 hz

  obtain ⟨g, hg, hg0⟩ := exists_theta_zero_ne hψ S T
  have hpt : ∀ f, IsThetaFunO ψ S T f → A f 0 = A g 0 / g 0 * f 0 := by
    intro f hf
    have e1 := hcomm (f * star g) (isTheta_mul_star hn hf hg) g hg
    have e2 := hcomm (g * star g) (isTheta_mul_star hn hg hg) f hf
    have e3 : f * star g * g = g * star g * f := by ring
    rw [e3, e2] at e1
    have e0 := congrFun e1 0
    simp only [Pi.mul_apply, Pi.star_apply] at e0
    have hs : star (g 0) ≠ 0 := star_ne_zero.2 hg0
    rw [div_mul_eq_mul_div, eq_div_iff hg0]
    apply mul_right_cancel₀ hs
    linear_combination e0

  refine ⟨A g 0 / g 0, fun f hf => ?_⟩
  funext x
  have h1 := hpt (heisO ψ S T x f) (isTheta_heis hE hf x)
  rw [hAc x f hf, heisO_apply_zero, heisO_apply_zero] at h1
  rw [Pi.smul_apply, smul_eq_mul]
  exact h1
end GlobalTheory.ThetaAllChar
