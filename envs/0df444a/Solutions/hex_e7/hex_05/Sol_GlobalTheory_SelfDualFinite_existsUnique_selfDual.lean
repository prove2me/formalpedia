-- Prove2me | solution 1 for GlobalTheory.SelfDualFinite.existsUnique_selfDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T19:45:19.199259+00:00
-- url     : https://prove2.me/submissions/ed022153-0e07-4f83-b144-67f27a989673

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_f9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalComponentsNontrivialAdelicCharacterStatement
import Definitions.hex_4a.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSelfDualOfDualSubgroups
import Definitions.hex_df.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSmallDualLattices
import Definitions.hex_8a.hex_05.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdditiveCharConductorExists
import Definitions.hex_ac.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DisjointSpanPerpLat
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_0c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueSelfDualMeasuresFinitePlace
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_SelfDualFinite_integral_indicator_mul
import Theorems.hex_12.hex_32.Thm_GlobalTheory_SelfDualFinite_integral_trunc
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_d3.hex_39.Thm_Formalism_MainNotions_GlobalTheoryTheory_GenusMassVolumes_SelfDual_eq_of_test
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_4f.hex_a1.Thm_GlobalTheory_CharConductor_eq_one_of_pow_near_one
import Theorems.hex_c6.hex_6b.Thm_GlobalTheory_ConductorAdicCompletion_eq_one_of_pow_near_one
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_9a.hex_06.Thm_GlobalTheory_JR_AbsInv_exists_selfDual
import Theorems.hex_d0.hex_3d.Thm_GlobalTheory_JR_AbsInv_fourB_fourB
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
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
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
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
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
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
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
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
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx Filter
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.SelfDualFinite
variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [MeasurableSpace V] [BorelSpace V]
variable [T2Space V] [LocallyCompactSpace V] [SecondCountableTopology V]
namespace GlobalTheory.SelfDualFinite
theorem _root_.solution (B : V → V → ℂ)
    (hB : Continuous (fun p : V × V => B p.1 p.2)) (hs : ∀ x y, B x y = B y x)
    (ha : ∀ x x' y, B (x + x') y = B x y * B x' y) (h0 : ∀ y, B 0 y = 1) (hn : ∀ x y, ‖B x y‖ = 1)
    (H : ∀ U ∈ 𝓝 (0 : V), ∃ M N : AddSubgroup V, (M : Set V) ⊆ U ∧ IsOpen (M : Set V) ∧ IsCompact (M : Set V) ∧
      IsOpen (N : Set V) ∧ IsCompact (N : Set V) ∧ (∀ y, y ∈ N ↔ ∀ x ∈ M, B x y = 1) ∧
      (∀ x, x ∈ M ↔ ∀ y ∈ N, B x y = 1)) : ∃! μ : Measure V, SelfDual μ B := by
  classical
  obtain ⟨μ, hμ, hinv⟩ := GlobalTheory.JR.AbsInv.exists_selfDual B hB hs ha H
  have hsd : SelfDual μ B := by
    refine ⟨hμ, fun Φ hc hk hI z => ?_⟩
    obtain ⟨U, hU⟩ := (𝓝 (0 : V)).exists_antitone_basis
    choose M N hMU hMo hMc hNo hNc hN hM using fun k => H (U k) (hU.mem k)
    have hvol : ∀ k, μ.real (N k) * μ.real (M k) = 1 := by
      intro k
      have hcl : IsClopen (M k : Set V) := ⟨(hMc k).isClosed, hMo k⟩
      have hχc : Continuous ((M k : Set V).indicator (fun _ => (1 : ℂ))) :=
        hcl.continuous_indicator continuous_const
      have hχs : HasCompactSupport ((M k : Set V).indicator (fun _ => (1 : ℂ))) :=
        HasCompactSupport.intro (hMc k) fun x hx => by simp [hx]
      have hlc : IsLocallyConstant ((M k : Set V).indicator (fun _ => (1 : ℂ))) := by
        refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
        by_cases hx : x ∈ (M k : Set V)
        · filter_upwards [hcl.isOpen.mem_nhds hx] with y hy
          rw [Set.indicator_of_mem hy, Set.indicator_of_mem hx]
        · filter_upwards [hcl.isClosed.isOpen_compl.mem_nhds hx] with y hy
          rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hx]
      have e1 := hinv _ ⟨hlc, hχs⟩ 0
      rw [GlobalTheory.JR.AbsInv.fourB_fourB μ B hB hs ha (M k) (N k) (hMo k) (hNo k) (hNc k) (hN k) (hM k) _ hχc hχs
        (fun x m hm => ?_)] at e1
      · simp only [neg_zero, Set.indicator_of_mem (show (0 : V) ∈ (M k : Set V) from (M k).zero_mem),
          mul_one] at e1
        rw [mul_comm]; exact_mod_cast e1
      · by_cases hx : x ∈ M k
        · simp [hx, (M k).add_mem hx hm]
        · have : x + m ∉ M k := fun h => hx (by simpa using (M k).sub_mem h hm)
          simp [hx, this]
    have hBc : ∀ y, Continuous fun x => B x y := fun y =>
      hB.comp (f := fun x : V => (x, y)) (by fun_prop)
    have hev : ∀ y, ∀ᶠ k in atTop, y ∈ N k := by
      intro y
      have : {x | ‖B x y - 1‖ < 1 / 2} ∈ 𝓝 (0 : V) :=
        (isOpen_lt ((hBc y).sub continuous_const).norm continuous_const).mem_nhds (by simp [h0])
      filter_upwards [hU.eventually_subset this] with k hk
      refine (hN k y).2 fun x hx => GlobalTheory.CharConductor.eq_one_of_pow_near_one fun n => ?_
      have e : B x y ^ n = B (n • x) y := by
        induction n with
        | zero => simp [h0]
        | succ n ih => rw [pow_succ, ih, succ_nsmul, ha]
      rw [e]
      exact hk (hMU k ((M k).nsmul_mem hx n))
    have t1 : Tendsto (fun k => ∫ y, (N k : Set V).indicator (fun _ => (1 : ℂ)) y *
        ((∫ x, Φ x * B x y ∂μ) * B y z) ∂μ) atTop (𝓝 (∫ y, (∫ x, Φ x * B x y ∂μ) * B y z ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun y => ‖∫ x, Φ x * B x y ∂μ‖) (fun k => ?_) hI.norm
        (fun k => ae_of_all _ fun y => ?_) (ae_of_all _ fun y => ?_)
      · exact (aestronglyMeasurable_const.indicator (hNo k).measurableSet).mul
          (hI.1.mul (hBc z).aestronglyMeasurable)
      · by_cases hy : y ∈ (N k : Set V) <;> simp [hy, hn]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev y] with k hk
        rw [Set.indicator_of_mem (by exact hk), one_mul]
    have t2 : Tendsto (fun k => (μ.real (N k) : ℂ) * ∫ x in M k, Φ (x - z) ∂μ) atTop (𝓝 (Φ (-z))) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hc' : Continuous fun x => Φ (x - z) := hc.comp (by fun_prop)
      have : {x | ‖Φ (x - z) - Φ (-z)‖ < ε / 2} ∈ 𝓝 (0 : V) :=
        (isOpen_lt (hc'.sub continuous_const).norm continuous_const).mem_nhds (by simp [hε])
      filter_upwards [hU.eventually_subset this] with k hk
      have hv : (μ.real (N k) : ℂ) * (μ.real (M k) : ℂ) = 1 := by exact_mod_cast hvol k
      have e : (μ.real (N k) : ℂ) * ∫ x in M k, Φ (x - z) ∂μ - Φ (-z) =
          (μ.real (N k) : ℂ) * ∫ x in M k, (Φ (x - z) - Φ (-z)) ∂μ := by
        rw [integral_sub (hc'.continuousOn.integrableOn_compact (hMc k))
          (continuousOn_const.integrableOn_compact (hMc k)), setIntegral_const, Complex.real_smul, mul_sub,
          ← mul_assoc, hv, one_mul]
      have b := norm_setIntegral_le_of_norm_le_const (μ := μ) (f := fun x => Φ (x - z) - Φ (-z))
        (hMc k).measure_lt_top (fun x hx => le_of_lt (hk (hMU k hx)))
      rw [dist_eq_norm, e, norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg]
      calc _ ≤ μ.real (N k) * (ε / 2 * μ.real (M k)) := mul_le_mul_of_nonneg_left b measureReal_nonneg
        _ = ε / 2 := by rw [mul_left_comm, hvol, mul_one]
        _ < ε := by linarith
    refine tendsto_nhds_unique t1 (t2.congr fun k => ?_)
    exact (integral_trunc μ B hB hs ha (M k) (N k) (hMo k) (hNo k) (hNc k) (hM k) Φ hc hk z).symm
  refine ⟨μ, hsd, fun ν hν => ?_⟩
  obtain ⟨M, N, -, hMo, hMc, hNo, hNc, hN, -⟩ := H Set.univ univ_mem
  refine hsd.eq_of_test hν ((M : Set V).indicator (fun _ => (1 : ℂ)))
    (IsClopen.continuous_indicator ⟨hMc.isClosed, hMo⟩ continuous_const)
    (HasCompactSupport.intro hMc fun x hx => by simp [hx]) ?_ 0 (by simp)
  simp only [integral_indicator_mul μ B ha M N hMo hN]
  exact (integrable_indicator_iff hNo.measurableSet).2 (continuousOn_const.integrableOn_compact hNc)
end GlobalTheory.SelfDualFinite
