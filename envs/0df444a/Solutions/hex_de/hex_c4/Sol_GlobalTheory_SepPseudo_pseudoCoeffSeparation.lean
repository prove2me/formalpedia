-- Prove2me | solution 1 for GlobalTheory.SepPseudo.pseudoCoeffSeparation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:54:15.898513+00:00
-- url     : https://prove2.me/submissions/ff946084-b709-43d6-891b-79cf3c6cf813

import Mathlib
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientUpqTrivial
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_99.hex_4f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LanglandsClassification
import Definitions.hex_b0.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PseudocoefficientTraceInfinitesimalStatement
import Definitions.hex_95.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryFactorKernelStatement
import Definitions.hex_fc.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfinitesimalCharacterDifferenceStatement
import Definitions.hex_6d.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfinitesimalCharacterFactorStatement
import Definitions.hex_24.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PositiveInducedModuleShiftStatement
import Definitions.hex_55.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryFactorEquivalenceStatement
import Definitions.hex_28.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IrreducibleKStableFiniteSubspaceStatement
import Definitions.hex_45.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PseudocoefficientSeparationOfHarishChandra
import Theorems.hex_8c.hex_f4.Thm_GlobalTheory_SepPseudo_wide_gap
import Theorems.hex_17.hex_82.Thm_GlobalTheory_SepPseudo_ujMat_surj
import Theorems.hex_b1.hex_7c.Thm_GlobalTheory_SepPseudo_isIrredOn_of_equiv
import Theorems.hex_f2.hex_0c.Thm_GlobalTheory_SepPseudo_isTempered_of_isUnitEquiv
import Theorems.hex_74.hex_36.Thm_CompanionTheory_D_gk_admitted_FinOfPIAux_diag_apply
import Theorems.hex_8e.hex_e0.Thm_CompanionTheory_D_gk_admitted_word_cons
import Theorems.hex_23.hex_e6.Thm_CompanionTheory_D_gk_admitted_word_nil
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_6e.hex_b8.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_trans
import Theorems.hex_91.hex_c3.Thm_CompanionTheory_LimBd_URep_UnitaryRep_coe_restrict_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_99.hex_17.Thm_Formalism_L2_Theta_ThetaTied_nontrivial
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_45.hex_84.Thm_GlobalTheory_GKModule_mem_kFinVec
import Theorems.hex_88.hex_be.Thm_GlobalTheory_HCChar_continuous_ujMat
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_61.hex_a2.Thm_GlobalTheory_Orb_IsUnitEquiv_hasTrace
import Theorems.hex_df.hex_2a.Thm_GlobalTheory_Orb_isTopIrreducible_repVia
import Theorems.hex_1f.hex_a3.Thm_GlobalTheory_Orb_isUnitaryRep_repVia
import Theorems.hex_ad.hex_f3.Thm_GlobalTheory_Published_Langlands_equiv_of_zero
import Theorems.hex_32.hex_48.Thm_GlobalTheory_RealInd_exists_isMinimalFlag
import Theorems.hex_35.hex_bd.Thm_GlobalTheory_RealInd_isIrrTempered_top_iff
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
import Theorems.hex_28.hex_a6.Thm_GlobalTheory_T_infinitesimal_character_difference
import Theorems.hex_de.hex_61.Thm_GlobalTheory_T_infinitesimal_character_factor
import Theorems.hex_8d.hex_d2.Thm_GlobalTheory_T_irreducible_K_stable_finite_subspace
import Theorems.hex_f9.hex_e1.Thm_GlobalTheory_T_positive_induced_module_shift
import Theorems.hex_61.hex_93.Thm_GlobalTheory_T_pseudocoefficient_trace_infinitesimal
import Theorems.hex_99.hex_3e.Thm_GlobalTheory_T_unitary_factor_equivalence
import Theorems.hex_99.hex_37.Thm_GlobalTheory_T_unitary_factor_kernel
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
attribute [local simp] CompanionTheory.D.gk.admitted.FinOfPIAux.diag_apply
attribute [local simp] CompanionTheory.D.gk.admitted.word_cons
attribute [local simp] CompanionTheory.D.gk.admitted.word_nil
attribute [local simp] CompanionTheory.LimBd.URep.UnitaryRep.coe_restrict_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.embOverOf_val
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.GKModule.mem_kFinVec
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
attribute [local simp] GlobalTheory.SmoothGlob.stdOp_apply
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
open MeasureTheory
open Formalism.REAL (UJ)
open Formalism.MainNotions.S (IsURepOn IsIrredOn UJset)
open GlobalTheory.Dec (HasInfChar UEquiv)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep IsUnitEquiv)
open GlobalTheory.OpTrace (HasTrace repOp)
open GlobalTheory.RealInd (IsIrrAdm groupRep IndModule)
open GlobalTheory.IndefiniteRowSideFullHecke.PseudoCoefficientSeparation (HasWideGaps)
open GlobalTheory GlobalTheory.SepPseudo
namespace GlobalTheory.SepPseudo
theorem _root_.solution (hA : GlobalTheory.Published.HarishChandraAnalyticity) (_hP : GlobalTheory.Published.PseudoCoefficientUpq)
    (hC : GlobalTheory.Published.HarishChandraCharacters) (hL : GlobalTheory.Published.LanglandsClassification) :
    GlobalTheory.IndefiniteRowSideFullHecke.PseudoCoefficientSeparation.PseudoCoeffSeparation := by
  intro r _ ε lam hlam X _ _ _ D hD μ _ f hf V _ _ _ π hπ c hc hc0
  have hinf : HasInfChar ε (fun a => (lam a : ℂ)) π :=
    GlobalTheory.T.pseudocoefficient_trace_infinitesimal hL hC r ε _ X D hD.1.2.2.1 hD.2 μ f hf V π hπ c hc hc0
  refine ⟨hinf, fun hU => ?_⟩
  obtain ⟨b, W₀, hW₀⟩ := GlobalTheory.RealInd.exists_isMinimalFlag ε
  obtain ⟨⟨I, hI, Z, hZ, hker⟩, -⟩ := hL.2.2.1 r ε b W₀ hW₀ V π hπ
  by_cases ha : 0 < I.a
  · exfalso
    have hsm := (GlobalTheory.T.irreducible_K_stable_finite_subspace r ε V π hU hπ.2.2).2
    have hgen := GlobalTheory.T.infinitesimal_character_factor hL r ε V π hπ hsm _ hinf I hI.2 Z hZ
    obtain ⟨I', ha', hj', hre, hgen'⟩ := GlobalTheory.T.positive_induced_module_shift hL r ε I ha _ hgen
    obtain ⟨i, j, hij, he⟩ := GlobalTheory.T.infinitesimal_character_difference hL r ε I' ha' hj' _ hgen'
    have hb := GlobalTheory.T.unitary_factor_kernel hA hL r ε V π hπ hU I hI.2 Z hZ hker ha
    have hpos : 0 < (I.s ⟨0, ha⟩).re := hI.2.2 _
    have hre' : ((lam i : ℝ) - lam j) = (I.s ⟨0, ha⟩).re := by
      rw [← hre, ← he]; simp
    rcases lt_or_gt_of_ne hij with h | h
    · have h1 : ((r : ℤ) : ℝ) ≤ ((lam i - lam j : ℤ) : ℝ) := Int.cast_le.2 (wide_gap hlam h)
      push_cast at h1
      linarith
    · have h1 : ((r : ℤ) : ℝ) ≤ ((lam j - lam i : ℤ) : ℝ) := Int.cast_le.2 (wide_gap hlam h)
      push_cast at h1
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      linarith
  · have ha0 : I.a = 0 := by omega
    obtain ⟨hM, U, hUρ⟩ := GlobalTheory.Published.Langlands.equiv_of_zero I ha0
    have ht := I.temp
    rw [show GlobalTheory.RealInd.leviOne ε I.W = ⊤ from hM] at ht
    obtain ⟨hσn, hσi, hσU, hσt⟩ := (GlobalTheory.RealInd.isIrrTempered_top_iff μ).1 ht
    have hAdm := (hL.1 r ε I).1
    have hρn : Nontrivial I.H := U.toLinearEquiv.toEquiv.nontrivial
    have hρU : IsURepOn (UJset ε) I.ρ := ⟨I.isCRepOn, fun g hg v => by
      rw [← U.norm_map, hUρ g hg v, hσU.2.1 g hg, U.norm_map], hAdm.2.1⟩
    have hρ : IsIrrAdm ε I.ρ := ⟨hρn, hAdm, isIrredOn_of_equiv U hUρ hσi⟩
    obtain ⟨T, hT⟩ := GlobalTheory.T.unitary_factor_equivalence hA r ε I.H I.ρ V π hρ hρU hπ hU Z hZ
    have hπσ : IsUnitEquiv (ujRep hσU) (ujRep hU) :=
      ⟨(T.trans U).symm, fun g v => by
        have hg : ujMat ε g ∈ UJset ε := g.2
        change (T.trans U).symm (I.σ (ujMat ε g) v) = π (ujMat ε g) ((T.trans U).symm v)
        apply (T.trans U).injective
        rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.trans_apply, hT _ hg, hUρ _ hg,
          ← LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]⟩
    have hπt : GlobalTheory.Orb.IsTempered μ (ujRep hU) := isTempered_of_isUnitEquiv hπσ hσt
    haveI := hπ.1
    have hc' : HasTrace (repOp (ujRep hU) μ f) c := hc
    have hπD : IsUnitEquiv (ujRep hU) (ujRep hD.1.2.2.1) := by
      by_contra hne
      have h0 := hf.trace_other V (ujRep hU)
        (GlobalTheory.Orb.isUnitaryRep_repVia hU (fun g => g.2) GlobalTheory.HCChar.continuous_ujMat)
        (GlobalTheory.Orb.isTopIrreducible_repVia hU (fun g => g.2) ujMat_surj hπ.2.2) hπt hne
      exact hc0 (hc'.2.symm.trans h0.2)
    refine ⟨?_, ?_⟩
    · obtain ⟨A, hA'⟩ := hπD
      refine ⟨A, fun g hg v => ?_⟩
      obtain ⟨g', rfl⟩ := ujMat_surj g hg
      exact hA' g' v
    · have h1 := hπD.symm.hasTrace hf.trace_self
      exact hc'.2.symm.trans h1.2
end GlobalTheory.SepPseudo
