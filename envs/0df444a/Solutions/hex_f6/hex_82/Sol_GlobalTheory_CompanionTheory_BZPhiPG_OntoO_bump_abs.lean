-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPhiPG.OntoO.bump_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T02:36:06.739301+00:00
-- url     : https://prove2.me/submissions/eef63120-da17-4538-80b7-68465a31162e

import Mathlib
import Definitions.hex_5d.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsBump
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_da.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantCompactSupportUnipotentStatement
import Definitions.hex_b4.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecompositionStatement
import Definitions.hex_a6.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCellStructureDataStatement
import Definitions.hex_96.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvaluationMapsLinearStatement
import Definitions.hex_08.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenEvaluationInducedStatement
import Definitions.hex_d4.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemSubmoduleOfBumpsStatement
import Definitions.hex_81.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BumpTranslateMemSubmoduleStatement
import Definitions.hex_1e.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSmallCompactOpenBetweenStatement
import Definitions.hex_2b.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LastRowUpdateNhdsGenerationStatement
import Definitions.hex_52.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOpenCellRetractionStatement
import Definitions.hex_fa.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellParabolicNearIdentityStatement
import Definitions.hex_68.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeylNotMemClosedCellStatement
import Definitions.hex_af.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedCellRightStableStatement
import Definitions.hex_83.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousShiftedOrbitMapStatement
import Definitions.hex_fc.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothVectorFixedParabolicNearOneStatement
import Definitions.hex_16.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarMeasureOpenNonemptyNeZeroStatement
import Definitions.hex_22.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenEvaluationSurjective
import Theorems.hex_a5.hex_49.Thm_GlobalTheory_CompanionTheory_BZPhiPG_OntoO_IsBump_right_inv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_2b.hex_2b.Thm_GlobalTheory_CompanionTheory_BZMirOnto_exists_bump
import Theorems.hex_07.hex_70.Thm_GlobalTheory_CompanionTheory_LeibPhi_IsHK_inter
import Theorems.hex_95.hex_9b.Thm_GlobalTheory_CompanionTheory_Rodier_SmIntEl_smInt_indicator
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_78.hex_b3.Thm_GlobalTheory_T_exists_small_compact_open_between
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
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
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG Topology
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.OntoO
variable {G M Z A D : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group M] [TopologicalSpace M]
  [IsTopologicalGroup M] [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A] [TopologicalSpace D]
namespace GlobalTheory.CompanionTheory.BZPhiPG.OntoO
theorem _root_.solution [MeasurableSpace D] (μ : MeasureTheory.Measure D) (H : Subgroup G) (σ : Representation ℂ H Z) (H' : Subgroup M)
    (ρ' : Representation ℂ H' A)
    (hbaseG : ∀ O ∈ 𝓝 (1 : G), ∃ K : Subgroup G, IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧ (K : Set G) ⊆ O)
    (hbaseM : ∀ O ∈ 𝓝 (1 : M), ∃ K : Subgroup M, IsOpen (K : Set M) ∧ IsCompact (K : Set M) ∧ (K : Set M) ⊆ O)
    (s : M →* G) (hsc : Continuous s) (w : G) (dE : D → G) (d₀ : D) (hd0 : dE d₀ = 1)
    (C : Set G) (hCc : IsClosed C) (hHC : ∀ h ∈ H, ∀ x ∈ C, h * x ∈ C) (hwC : w ∉ C)
    (q : Z →ₗ[ℂ] A) (χ : M →* ℂˣ) (hχ : IsOpen (χ.ker : Set M))
    (e : cIndSpace H σ → M → A)
    (e_def : ∀ f m, e f m = ((χ m : ℂˣ) : ℂ) • q (GlobalTheory.CompanionTheory.Rodier.smInt μ fun d => f.1.1.1 (dE d * (w * s m))))
    (fib : ∀ (f : cIndSpace H σ) (y : G), IsLocallyConstant (fun d => f.1.1.1 (dE d * y)) ∧
      HasCompactSupport (fun d => f.1.1.1 (dE d * y)))
    (mem : ∀ f : cIndSpace H σ, (∀ x ∈ C, f.1.1.1 x = 0) → ∃ y : cIndSpace H' ρ', y.1.1.1 = e f)
    (force2 : ∀ O ∈ 𝓝 (1 : G), ∃ N ∈ 𝓝 (1 : G), ∀ h ∈ H, ∀ (d : D) (x : G), x ∈ N → dE d * w = h * w * x → h ∈ O)
    (force : ∀ O ∈ 𝓝 (1 : M), ∃ N ∈ 𝓝 (1 : G), ∀ h ∈ H, ∀ (d : D) (m : M) (x : G), x ∈ N →
      dE d * w * s m = h * w * x → ∃ a ∈ H', ∃ x' ∈ O, m = a * x')
    (vol : ∀ E Y : Set D, IsOpen E → E.Nonempty → IsCompact Y → E ⊆ Y → (μ E).toReal ≠ 0)
    (v₀ : Z) (hv0 : v₀ ≠ 0) (hfix₀ : ∃ O ∈ 𝓝 (1 : G), ∀ a : H, (a : G) ∈ O → σ a v₀ = v₀)
    (v : A) (hq : q v₀ = v) (O : Subgroup M) (hO : IsOpen (O : Set M)) :
    ∃ K₂ : Subgroup M, K₂ ≤ O ∧ IsOpen (K₂ : Set M) ∧ IsCompact (K₂ : Set M) ∧ ∃ f : cIndSpace H σ,
      (∀ x ∈ C, f.1.1.1 x = 0) ∧ ∃ b : cIndSpace H' ρ', e f = b.1.1.1 ∧ ∃ α : ℂ, α ≠ 0 ∧ IsBump H' ρ' K₂ 1 (α • v) b := by
  obtain ⟨O₁, hO₁, hfix⟩ := hfix₀
  obtain ⟨N₂, hN₂, hforce2⟩ := force2 O₁ hO₁
  have h1 : {x | w * x ∉ C} ∈ 𝓝 (1 : G) :=
    (hCc.isOpen_compl.preimage (by fun_prop : Continuous fun x => w * x)).mem_nhds (by simpa using hwC)
  have h2 : {x | w * x * w⁻¹ ∈ O₁} ∈ 𝓝 (1 : G) :=
    (Continuous.tendsto' (by fun_prop : Continuous fun x => w * x * w⁻¹) 1 1 (by simp)) hO₁
  obtain ⟨K₀, hK₀o, hK₀c, hK₀⟩ := hbaseG _ (Filter.inter_mem (Filter.inter_mem hN₂ h1) h2)
  have h3 : (O : Set M) ∩ (s ⁻¹' (K₀ : Set G)) ∩ (χ.ker : Set M) ∈ 𝓝 (1 : M) :=
    ((hO.inter (hK₀o.preimage hsc)).inter hχ).mem_nhds ⟨⟨O.one_mem, by simp [K₀.one_mem]⟩, one_mem _⟩
  obtain ⟨K₂, hK₂o, hK₂c, hK₂⟩ := hbaseM _ h3
  obtain ⟨N₁, hN₁, hforce⟩ := force K₂ (hK₂o.mem_nhds K₂.one_mem)
  obtain ⟨K, hKo, hKc, hCK, hKK₀, hKfac⟩ := GlobalTheory.T.exists_small_compact_open_between hbaseG K₀ (K₂.map s) hK₀o hK₀c
    (by rintro _ ⟨x, hx, rfl⟩; exact (hK₂ hx).1.2) N₁ hN₁
  obtain ⟨B, hB⟩ := GlobalTheory.CompanionTheory.BZMirOnto.exists_bump H σ K hKo hKc w v₀
    (fun a x hx e => hfix a (by rw [e]; exact (hK₀ (hKK₀ hx)).2))
  have hB' : IsBump H σ K w v₀ B := hB
  have hvan : ∀ x ∈ C, B.1.1.1 x = 0 := by
    intro x hx
    by_contra hne
    have hex : ∃ a : H, ∃ z ∈ K, x = (a : G) * w * z := by_contra fun h => hne (hB.2 x h)
    obtain ⟨a, z, hz, rfl⟩ := hex
    have hmem := hHC _ (inv_mem a.2) _ hx
    have e : (a : G)⁻¹ * ((a : G) * w * z) = w * z := by group
    rw [e] at hmem
    exact (hK₀ (hKK₀ hz)).1.2 hmem
  obtain ⟨y, hy⟩ := mem B hvan
  obtain ⟨hl, hc⟩ := fib B (w * s 1)
  set φ : D → Z := fun d => B.1.1.1 (dE d * (w * s 1)) with hφ
  have hdich : ∀ d, φ d = v₀ ∨ φ d = 0 := by
    intro d
    have e0 : dE d * (w * s 1) = dE d * w := by rw [map_one, mul_one]
    by_cases hex : ∃ a : H, ∃ z ∈ K, dE d * w = (a : G) * w * z
    · obtain ⟨a, z, hz, e⟩ := hex
      left
      rw [hφ]
      simp only
      rw [e0, e, hB.1 a z hz]
      exact hfix a (hforce2 a a.2 d z (hK₀ (hKK₀ hz)).1.1 e)
    · right
      rw [hφ]
      simp only
      rw [e0]
      exact hB.2 _ hex
  have h0 : φ d₀ = v₀ := by
    have e0 : dE d₀ * (w * s 1) = ((1 : H) : G) * w * 1 := by
      rw [hd0, map_one]; simp
    rw [hφ]
    simp only
    rw [e0, hB.1 1 1 (one_mem _), map_one, Module.End.one_apply]
  set E : Set D := φ ⁻¹' {v₀} with hE
  have hφE : φ = E.indicator fun _ => v₀ := by
    funext d
    by_cases hd : d ∈ E
    · rw [Set.indicator_of_mem hd]; exact hd
    · rw [Set.indicator_of_notMem hd]
      exact (hdich d).resolve_left hd
  have hvol : (μ E).toReal ≠ 0 := by
    refine vol E (tsupport φ) (hl.isOpen_fiber _) ⟨d₀, h0⟩ hc fun d hd => subset_tsupport _ ?_
    rw [Function.mem_support, show φ d = v₀ from hd]
    exact hv0
  have hval : e B 1 = (((μ E).toReal : ℝ) : ℂ) • v := by
    rw [e_def, map_one, Units.val_one, one_smul]
    show q (GlobalTheory.CompanionTheory.Rodier.smInt μ φ) = _
    rw [hφE, GlobalTheory.CompanionTheory.Rodier.SmIntEl.smInt_indicator, map_smul, hq]
  have hinv : ∀ x ∈ K₂, e B x = e B 1 := by
    intro x hx
    have e2 : χ x = 1 := (hK₂ hx).2
    rw [e_def, e_def, e2, map_one, Units.val_one]
    congr 3
    funext d
    have hs : s x ∈ K := hCK ⟨x, hx, rfl⟩
    rw [map_one, mul_one, ← mul_assoc]
    exact hB'.right_inv _ _ hs
  have hzero : ∀ g, (¬ ∃ a : H', ∃ x ∈ K₂, g = (a : M) * 1 * x) → e B g = 0 := by
    intro g hg
    have hz : ∀ d, B.1.1.1 (dE d * (w * s g)) = 0 := by
      intro d
      apply hB.2
      rintro ⟨a, z, hz, e⟩
      obtain ⟨n, hn, _, ⟨x₂, hx₂, rfl⟩, rfl⟩ := hKfac z hz
      have e2 : dE d * w * s (g * x₂⁻¹) = (a : G) * w * n := by
        have e3 : s (g * x₂⁻¹) = s g * (s x₂)⁻¹ := by rw [map_mul, map_inv]
        calc dE d * w * s (g * x₂⁻¹) = dE d * (w * s g) * (s x₂)⁻¹ := by rw [e3]; group
          _ = (a : G) * w * (n * s x₂) * (s x₂)⁻¹ := by rw [e]
          _ = (a : G) * w * n := by group
      obtain ⟨a', ha', x', hx', e3⟩ := hforce a a.2 d _ n hn e2
      refine hg ⟨⟨a', ha'⟩, x' * x₂, mul_mem hx' hx₂, ?_⟩
      have : g = (g * x₂⁻¹) * x₂ := by group
      rw [this, e3]
      simp [mul_assoc]
    have e1 : (fun d => B.1.1.1 (dE d * (w * s g))) = (∅ : Set D).indicator fun _ => (0 : Z) := by
      funext d
      simpa using hz d
    rw [e_def, e1, GlobalTheory.CompanionTheory.Rodier.SmIntEl.smInt_indicator, smul_zero, map_zero, smul_zero]
  refine ⟨K₂, fun x hx => (hK₂ hx).1.1, hK₂o, hK₂c, B, hvan, y, hy.symm, (((μ E).toReal : ℝ) : ℂ), Complex.ofReal_ne_zero.2 hvol, fun a x hx => ?_, fun g hg => ?_⟩
  · have e1 : y.1.1.1 ((a : M) * x) = ρ' a (y.1.1.1 x) := y.1.1.2 a x
    rw [mul_one, e1, hy, hinv x hx, hval]
  · rw [hy]
    exact hzero g hg
end GlobalTheory.CompanionTheory.BZPhiPG.OntoO
