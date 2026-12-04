-- Prove2me | solution 1 for GlobalTheory.NewPrime.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:29:49.373649+00:00
-- url     : https://prove2.me/submissions/502cc5b4-ebca-4be4-b33a-4e98b92c23c2

import Mathlib
import Definitions.hex_5c.hex_77.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Small2
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_0b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCConj
import Definitions.hex_86.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisTwistedSelmerAuxprimesOfMatrixAndBounds
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAuxiliaryPrimesPrescribedFrobenius
import Definitions.hex_29.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOpenNormalSubgroupUnderInertia
import Definitions.hex_f5.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevInductionGrowBoundOfPresentationStatement
import Definitions.hex_25.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UniversalSelmerCocycleMapAlgHomStatement
import Definitions.hex_db.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComparisonCocyclesStatement
import Definitions.hex_9c.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerUnramifiedOfVanishInertiaGeneratorsStatement
import Definitions.hex_42.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedRepresentationKillsSmallSubgroupStatement
import Definitions.hex_8a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetNeZeroOfLowestFormNeZeroPresentationStatement
import Definitions.hex_46.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UniversalCocycleRowsRelationNewPlaceStatement
import Definitions.hex_63.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReciprocityRelaxedSelmerDualSelmerNewPlaceStatement
import Definitions.hex_4d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNewPlaceFrobeniusConjugateModOpenNormalSubStatement
import Definitions.hex_0e.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLambdaAlgebraHomEvaluationStatement
import Definitions.hex_65.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalEqZeroOfLowCoeffOfNilpotentMultipleStatement
import Definitions.hex_71.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteLocalRingPolyDividesVarPowStatement
import Definitions.hex_b7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SetupOfFactorStatement
import Definitions.hex_cd.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniversalSelmerCocycleBaseChangeStatement
import Definitions.hex_35.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PerfectPairingFiniteModuleRowsCriterionStatement
import Definitions.hex_7e.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoInvDualOfSetupStatement
import Definitions.hex_e4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDualSelmerClassNotKilledStatement
import Definitions.hex_49.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerOrderFormulaDualSelmerStatement
import Definitions.hex_83.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalInvariantsKilledStatement
import Definitions.hex_6e.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSmallSubgroupCocycleFormNeZeroStatement
import Definitions.hex_ef.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOpenNormalSubgroupTwoCocyclesStatement
import Definitions.hex_d0.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaVanishingNoInvariantsFirstHalfPlacesStatement
import Definitions.hex_58.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRingSqZeroNilpotentAugmentedStatement
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalEqZeroLowCoeffThreeNilpotentsStatement
import Definitions.hex_b1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AntiOfKer
import Theorems.hex_1f.hex_04.Thm_GlobalTheory_NewPrime_small_inf
import Theorems.hex_4b.hex_d7.Thm_GlobalTheory_NewPrime_anti_of_ker
import Theorems.hex_6d.hex_1a.Thm_GlobalTheory_NewPrime_IsChar_eq_one
import Theorems.hex_e7.hex_49.Thm_GlobalTheory_NewPrime_IsChar_single
import Theorems.hex_9d.hex_34.Thm_GlobalTheory_NewPrime_det_ne_zero
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_b3.hex_fa.Thm_GlobalTheory_ChosenPrimes_dec_le
import Theorems.hex_59.hex_b4.Thm_GlobalTheory_LowDet_det_ne_zero
import Theorems.hex_2b.hex_44.Thm_GlobalTheory_NewPrime_exists_isDual
import Theorems.hex_17.hex_ef.Thm_GlobalTheory_PrimeToInertia_l_mem
import Theorems.hex_c2.hex_c1.Thm_GlobalTheory_ResSel_SmallSub_l_mem
import Theorems.hex_9a.hex_91.Thm_GlobalTheory_SelObstruction_l_mem
import Theorems.hex_2b.hex_7a.Thm_GlobalTheory_T_aeval_eq_zero_low_coeff_three_nilpotents
import Theorems.hex_4f.hex_b9.Thm_GlobalTheory_T_aeval_eq_zero_of_low_coeff_of_nilpotent_multiple
import Theorems.hex_44.hex_0d.Thm_GlobalTheory_T_chebotarevInductionGrowBound_of_presentation
import Theorems.hex_57.hex_b3.Thm_GlobalTheory_T_exists_dual_selmer_class_not_killed
import Theorems.hex_37.hex_22.Thm_GlobalTheory_T_exists_finiteLocalRing_poly_divides_var_pow
import Theorems.hex_de.hex_88.Thm_GlobalTheory_T_exists_lambda_algebra_hom_evaluation
import Theorems.hex_6d.hex_90.Thm_GlobalTheory_T_exists_newPlace_frobeniusConjugate_modOpenNormalSubgroup
import Theorems.hex_92.hex_02.Thm_GlobalTheory_T_exists_open_normal_subgroup_two_cocycles
import Theorems.hex_b6.hex_3a.Thm_GlobalTheory_T_exists_ring_sq_zero_nilpotent_augmented
import Theorems.hex_f7.hex_17.Thm_GlobalTheory_T_exists_smallSubgroup_cocycleForm_ne_zero
import Theorems.hex_01.hex_35.Thm_GlobalTheory_T_exists_universalSelmerCocycle_baseChange
import Theorems.hex_20.hex_fb.Thm_GlobalTheory_T_inertiaVanishing_noInvariants_firstHalfPlaces
import Theorems.hex_51.hex_35.Thm_GlobalTheory_T_local_invariants_killed_alt
import Theorems.hex_05.hex_a3.Thm_GlobalTheory_T_noInvDual_of_setup_of_isDual_of_tame_inertia
import Theorems.hex_2c.hex_b7.Thm_GlobalTheory_T_perfect_pairing_finite_module_rows_criterion
import Theorems.hex_20.hex_94.Thm_GlobalTheory_T_selmer_order_formula_dual_selmer
import Theorems.hex_84.hex_db.Thm_GlobalTheory_T_setup_and_antiHom_of_kills
import Theorems.hex_88.hex_cf.Thm_GlobalTheory_TameQuot_IsUnifRoot_ne_zero
import Theorems.hex_8f.hex_b3.Thm_GlobalTheory_TateTop_Gen_congr
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map
import Theorems.hex_a3.hex_be.Thm_GlobalTheory_TwSys_toLam_surjective
import Theorems.hex_6b.hex_3a.Thm_GlobalTheory_TwistDet_over_refl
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet
noncomputable section
open GlobalTheory GlobalTheory.NewPrime
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} {bkP : BKPh X}
  {i : X.Tw} {s : X.Sig i}
namespace GlobalTheory.NewPrime
theorem _root_.solution : Cheb → PoitouTateTotallyComplex → CohDimTwo → TameLocal → LocalFiniteness → LocalTateDuality → LocalEulerChar → GlobalFiniteness → GlobalEulerChar → UnramifiedOrthogonality → Gen.ArchimedeanSignatureMatching → ∀ (D : Formalism.BasicNotions.D7) (N : NData D.R D.host D.what₂) (X : NTw D.R D.host D.what₂ D.LL0 N) (bkP : BKPh X), ThmS bkP → ∀ (i : X.Tw) (s : X.Sig i), GalHyp bkP i s → Step bkP i s := by
  intro hC hPT _ hT hLF hLD hLE hGF hGE _ h4 D N X bkP hS i s hG hl M R n H S d A₀ L z P w e hn he hM h3 hAdm hLH hz hL hSt hFit
  classical
  have hM1 : 1 ≤ M := by omega
  have hMν : nu X i + 1 ≤ M := by omega
  have hp : (X.l i).Prime := (X.lPrime i).out
  by_cases hNF : NF bkP i s M d P (2 * (e + 1) * w + 2)
  · obtain ⟨P', hE, hSt', -⟩ := GlobalTheory.T.exists_newPlace_frobeniusConjugate_modOpenNormalSubgroup hC D N X i s M R n d A₀ L z P hM1 hz hL hSt hn H S hAdm hLH L 1 hL.1.1 hL.1.2.1
      le_rfl L.one_mem (fun _ _ => map_one _) (fun b _ => (hSt.2.1 b).1 _ (over_refl _) _ (N.plOm.2 _))
    exact ⟨P', hE, hSt', (GlobalTheory.T.chebotarevInductionGrowBound_of_presentation hT D N X bkP hS i s hG hl M R n d A₀ L z P P' _ hn hM h3 hz hL hSt' hE).1 hNF⟩
  unfold NF at hNF
  push Not at hNF
  obtain ⟨Q, hQ, a, Φ, hΦ, F₀, hF₀, hc₀⟩ := hNF
  rcases hFit Q hQ a Φ hΦ with rfl | ⟨b, b', hb⟩
  · exfalso
    have hK : Kills i (X.O0 i ⧸ idl i) := fun x hx => Ideal.Quotient.eq_zero_iff_mem.2 hx
    obtain ⟨φ, hφ, -⟩ := GlobalTheory.T.exists_lambda_algebra_hom_evaluation D N X i M (Fin R ⊕ Fin n) _ (fun _ => (0 : X.O0 i ⧸ idl i)) hl hMν hK
      (fun _ => zero_pow (pow_ne_zero _ hp.ne_zero))
    have e1 := hφ F₀
    rw [hF₀, Matrix.det_isEmpty, map_one, GlobalTheory.T.aeval_eq_zero_of_low_coeff_of_nilpotent_multiple _ _ _ (0 : X.O0 i ⧸ idl i) 1 (fun _ => 0) F₀ (pow_one _) (fun _ => dvd_rfl)
      (fun u hu => hK _ (hc₀ u (by omega)))] at e1
    have e2 : (1 : X.O0 i) ∈ Ideal.span {(X.l i : X.O0 i) ^ nu X i} * IsLocalRing.maximalIdeal (X.O0 i) :=
      Ideal.Quotient.eq_zero_iff_mem.1 e1
    exact (IsLocalRing.maximalIdeal.isMaximal (X.O0 i)).ne_top ((Ideal.eq_top_iff_one _).2 (Ideal.mul_le_inf e2).2)
  obtain ⟨F₁, hF₁⟩ := GlobalTheory.TwSys.toLam_surjective X i M (Fin R ⊕ Fin n) (Φ.adjugate b b')
  let K : Set (Fin R ⊕ Fin n) := {q | ∃ j : Fin R, n ≤ j.val ∧ q = .inl j}
  have := X.twistBaseCoefficientRing_residueField_finite i
  obtain ⟨A, _, _, _, _, t, a₀, hK, htK, ht2, haK, hau, hdvd⟩ := GlobalTheory.T.exists_finiteLocalRing_poly_divides_var_pow (X.O0 i) ((X.l i : X.O0 i) ^ nu X i) e w _ K F₁ he (by
    obtain ⟨m, h1, h2, h3⟩ := hb F₁ hF₁
    exact ⟨m, h1, by rintro q ⟨j, hj, rfl⟩; exact h2 j hj, h3⟩)
  change Kills i A at hK
  letI : TopologicalSpace A := ⊥
  haveI : DiscreteTopology A := ⟨rfl⟩
  have ht0 : t ^ X.l i ^ (M - nu X i - 1) = 0 := pow_eq_zero_of_le (by omega) htK
  obtain ⟨φ, hφ, hκ⟩ := GlobalTheory.T.exists_lambda_algebra_hom_evaluation D N X i M _ A (fun q => a₀ q * t) hl hMν hK (fun q => by rw [mul_pow, ht0, mul_zero])
  obtain ⟨κ, hκφ, hκ⟩ := hκ (fun q => d (P q))
  have hker : ∀ g, (∀ q ∉ K, d (P q) g = 1) → κ g = 1 := fun g hg => hκ.eq_one fun q => by
    by_cases hq : q ∈ K
    · exact Or.inl (by rw [haK q hq, zero_mul])
    · exact Or.inr (hg q hq)
  obtain ⟨hSet, hAnti, hκz⟩ := GlobalTheory.T.setup_and_antiHom_of_kills D N X bkP i s hG M _ P _ A₀ Q hSt.1 hQ A κ hK (fun g hg => hker g fun q _ => hg q)
  obtain ⟨Z, hZ⟩ := GlobalTheory.T.exists_universalSelmerCocycle_baseChange D N X bkP i s M _ _ Q a Φ hΦ A φ κ hκφ hK
  have hdet : (Φ.map φ).det = 0 := by
    have e1 := (φ : _ →+* A).map_det Φ
    rw [RingHom.coe_coe, ← hF₀, hφ, GlobalTheory.T.aeval_eq_zero_of_low_coeff_of_nilpotent_multiple _ _ _ t _ _ F₀ htK (fun _ => dvd_mul_left _ _)
      (fun u hu => hK _ (hc₀ u hu))] at e1
    exact e1.symm
  have hadj : (Φ.map φ).adjugate b b' ∣ t ^ ((e + 1) * w) := by
    have e1 := congrFun (congrFun ((φ : _ →+* A).map_adjugate Φ) b) b'
    rw [← hφ, hF₁] at hdvd
    exact e1 ▸ hdvd
  generalize Φ.map φ = Ψ at hZ hdet hadj
  obtain ⟨ρ, hρ⟩ := exists_isDual i s
  have hl0 : X.l i ^ (nu X i + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
  obtain ⟨Y, _, _, _, β, hβ, hcog⟩ := GlobalTheory.T.perfect_pairing_finite_module_rows_criterion A (X.l i ^ (nu X i + 1)) hl0 (by
    have e1 := hK _ (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (GlobalTheory.ResSel.SmallSub.l_mem X i))
    rw [map_mul, map_pow, map_natCast] at e1
    rw [Nat.cast_pow, pow_succ, e1])
  letI : TopologicalSpace Y := ⊥
  haveI : DiscreteTopology Y := ⟨rfl⟩
  have hNI := GlobalTheory.T.noInvDual_of_setup_of_isDual_of_tame_inertia D N X bkP i s A κ Q ρ z hSet hρ hz
  obtain ⟨y, hy, hyc⟩ := GlobalTheory.T.exists_dual_selmer_class_not_killed D N X bkP i s A κ Q ρ hSet hK hρ hNI
    (GlobalTheory.T.selmer_order_formula_dual_selmer hPT hLF hLD hLE hGF hGE h4 D N X bkP i s A κ Q ρ hSet hK hρ hNI) Y β hβ a Ψ Z hZ ((X.l i : A) ^ nu X i * t ^ ((e + 1) * w)) t
    (Ψ.adjugate b) b'
    (GlobalTheory.T.local_invariants_killed_alt hT D N X bkP i s hl M R n d A₀ L z P hM1 hz hL hSt A κ Q ρ t a₀ hQ hSet hK hρ hκ
      (fun q => hau _ (by rintro ⟨j, -, h⟩; cases h)) A)
    (by
      have e1 := congrFun (Matrix.adjugate_mul Ψ) b
      rw [hdet, zero_smul] at e1
      exact e1)
    (fun h0 => ht2 (by
      obtain ⟨c, hc⟩ := hadj
      rw [map_pow, map_natCast]
      have e1 : t ^ (2 * (e + 1) * w + 1) = t ^ ((e + 1) * w) * t * t ^ ((e + 1) * w) := by ring
      rw [e1]
      nth_rewrite 2 [hc]
      linear_combination c * h0))
  let L' : Subgroup (GE N) := L ⊓ ⨅ q : {q // q ∉ K}, (d (P q.1)).ker
  have hL' : Small2 i s M L' z := small_inf hL (fun q : {q // q ∉ K} => d (P q.1)) (fun q => (hSt.1.2.2 q.1).1)
    (fun q => (hSt.1.2.2 q.1).2.1)
  have hmem : ∀ g, g ∈ L' ↔ g ∈ L ∧ ∀ q ∉ K, d (P q) g = 1 := fun g => by
    simp [L', Subgroup.mem_iInf, MonoidHom.mem_ker, -Sum.forall]
  have hκL : ∀ g ∈ L', κ g = 1 := fun g hg => hker g ((hmem g).1 hg).2
  have hx₀ : matAct Ψ (fun c => Ψ.adjugate c b') = 0 := by
    funext u
    have e1 := congrFun (congrFun (Matrix.mul_adjugate Ψ) u) b'
    rw [hdet, zero_smul] at e1
    exact e1
  obtain ⟨h, hh, hB⟩ := GlobalTheory.T.exists_smallSubgroup_cocycleForm_ne_zero D N X bkP i s hl M L' z hMν hz hL' A κ Q ρ hSet hK hρ hAnti (hκz z hz) hκL a Ψ Z hZ _ b _ y
    hx₀ hadj hyc
  obtain ⟨x, hx, -⟩ := (hZ A).1 _ hx₀
  rw [← hx] at hB
  obtain ⟨U, hUo, hUn, hUL, hUm, hUB⟩ := GlobalTheory.T.exists_open_normal_subgroup_two_cocycles D N X i s hl M L' z hMν hL' A κ ρ hK hρ hκL x y h hh hB
  obtain ⟨P', hE, hSt', σ, γ, g, hNew, hdσ, hg⟩ := GlobalTheory.T.exists_newPlace_frobeniusConjugate_modOpenNormalSubgroup hC D N X i s M R n d A₀ L z P hM1 hz hL hSt hn H S hAdm hLH U h
    hUo hUn (hUL.trans inf_le_left) hh.1
    (fun c hc => ((hmem h).1 hh).2 _ (by rintro ⟨j, hj, h⟩; cases h; omega))
    (fun c hc => by
      have hI : ∀ τ ∈ Ine (F := D.host.E) (N.plOm.1 (P (.inl c))), τ ∈ L' := fun τ hτ =>
        (hmem τ).2 ⟨(hSt.2.1 c).1 _ (over_refl _) _ (N.plOm.2 _) hτ, fun q hq =>
          (hSt.1.2.2 q).2.2.2.1 _ (fun h => hq ⟨c, hc, hSt.1.2.1 _ _ h⟩) _ (N.plOm.2 _) τ hτ⟩
      intro τ hτ
      have e1 := (GlobalTheory.T.inertiaVanishing_noInvariants_firstHalfPlaces hT D N X bkP i s hG hl M R n d A₀ L z P hMν hz hL hSt A κ _ hK hSet.2.2.2.2.1 (Or.inl rfl) A c).2
        hAnti (fun τ hτ => hκL τ (hI τ hτ)) x τ hτ
      have e2 := (GlobalTheory.T.inertiaVanishing_noInvariants_firstHalfPlaces hT D N X bkP i s hG hl M R n d A₀ L z P hMν hz hL hSt A κ⁻¹ ρ hK
        (fun g => (hSet.2.2.2.2.1 g).imp fun k hk => by rw [MonoidHom.inv_apply, inv_pow, hk, inv_one]) (Or.inr hρ) A c).2
        (fun g g' hg => by rw [MonoidHom.inv_apply, MonoidHom.inv_apply, hAnti g g' hg])
        (fun τ hτ => by rw [MonoidHom.inv_apply, hκL τ (hI τ hτ), inv_one]) y τ hτ
      exact hUm τ (hI τ hτ) e1.1 e1.2 e2.1 e2.2)
  refine ⟨P', hE, hSt', fun Q' hQ' a' Φ' hΦ' F' hF' => ?_⟩
  by_contra hcon
  push Not at hcon
  have hr : 0 < 2 * D.R.r := by have := hG.2.2.2.2.2.2; omega
  obtain ⟨B, _, _, j, π, x₁, x₂, hπj, hπk, h1, h2, h11, h22, h12⟩ := GlobalTheory.T.exists_ring_sq_zero_nilpotent_augmented (X.O0 i) A _ hr
  have hK' : Kills i B := fun u hu => by rw [← j.commutes, hK u hu, map_zero]
  let q₀ : Fin R ⊕ Fin (n + 1) := .inr (Fin.last n)
  let q₁ : Fin R ⊕ Fin n := .inl ⟨n, hn⟩
  let em : Fin R ⊕ Fin n → Fin R ⊕ Fin (n + 1) := Sum.map id Fin.castSucc
  let ξ : Fin R ⊕ Fin (n + 1) → B := Sum.elim (fun c => if c = ⟨n, hn⟩ then x₂ else j (a₀ (.inl c) * t))
    (Fin.lastCases x₁ fun c => j (a₀ (.inr c) * t))
  have hcases : ∀ q', q' = q₀ ∨ ∃ q, q' = em q := by
    rintro (c | c)
    · exact Or.inr ⟨.inl c, rfl⟩
    · exact Fin.lastCases (Or.inl rfl) (fun c => Or.inr ⟨.inr c, rfl⟩) c
  have hne : ∀ q, em q ≠ q₀ := by
    rintro (c | c) h
    · exact Sum.inl_ne_inr h
    · exact Fin.castSucc_ne_last c (Sum.inr.inj h)
  have hξ0 : ξ q₀ = x₁ := by simp [ξ, q₀]
  have hξ1 : ξ (em q₁) = x₂ := by simp [ξ, q₁, em]
  have hξ : ∀ q, q ≠ q₁ → ξ (em q) = j (a₀ q * t) := by
    rintro (c | c) h
    · have : c ≠ ⟨n, hn⟩ := fun h' => h (congrArg _ h')
      simp [ξ, em, this]
    · simp [ξ, em]
  have hξ3 : ∀ q, j t ∣ ξ q ∨ ξ q = x₁ ∨ ξ q = x₂ := fun q' => by
    rcases hcases q' with rfl | ⟨q, rfl⟩
    · exact Or.inr (Or.inl hξ0)
    · by_cases hq : q = q₁
      · exact Or.inr (Or.inr (hq ▸ hξ1))
      · exact Or.inl (by rw [hξ q hq, map_mul]; exact dvd_mul_left _ _)
  obtain ⟨φ', hφ', hκ'⟩ := GlobalTheory.T.exists_lambda_algebra_hom_evaluation D N X i M _ B ξ hl hMν hK' (fun q => by
    rcases hξ3 q with ⟨c, hc⟩ | hc | hc <;> rw [hc]
    · rw [mul_pow, ← map_pow, ht0, map_zero, zero_mul]
    · exact pow_eq_zero_of_le (m := 2) (by omega) (by rw [sq, h11])
    · exact pow_eq_zero_of_le (by omega) h22)
  obtain ⟨κ', hκφ', hκ'⟩ := hκ' (fun q => d (P' q))
  obtain ⟨Z', hZ'⟩ := GlobalTheory.T.exists_universalSelmerCocycle_baseChange D N X bkP i s M _ _ Q' a' Φ' hΦ' B φ' κ' hκφ' hK'
  have hP' : ∀ q, P' (em q) = P q := hE
  have hσL : σ ∈ L' := by
    have e1 := hL'.1.2.1.conj_mem _ (L'.mul_mem (hUL hg) hh) g⁻¹
    rwa [show g⁻¹ * (g * σ * g⁻¹ * h⁻¹ * h) * g⁻¹⁻¹ = σ by group] at e1
  have hunr : ∀ q', q' ≠ q₀ → ∀ τ ∈ Ine (F := D.host.E) (N.plOm.1 (P' q₀)), d (P' q') τ = 1 := fun q' hq' τ hτ =>
    (hSt'.1.2.2 q').2.2.2.1 _ (fun h => hq' (hSt'.1.2.1 _ _ h)) _ (N.plOm.2 _) τ hτ
  have hDec : DecV N (P' q₀) ≤ L' := GlobalTheory.ChosenPrimes.dec_le (N.plOm.2 _) hL'.1.1
    (fun τ hτ => (hmem τ).2 ⟨hNew.2.2.2.1 hτ.1, fun q _ => hP' q ▸ hunr _ (hne q) τ hτ⟩) hNew.2.2.2.2.2.1 hσL
  refine det_ne_zero hPT hT hl h3 hL hNew (Q' := Q') hSet hK hρ hAnti (fun g hg => hκL g (hDec hg)) (fun v => ?_) hβ hcog hZ hy b'
    (hx ▸ hUB σ g hg) π (fun u => ⟨j u, hπj u⟩) hπk h1 h2 h11 h22 h12 (κ' := κ') (fun g => ?_) hK'
    (anti_of_ker (fun q => d (P' q)) (fun q => (hSt'.1.2.2 q).2.1) κ' fun g hg => hκ'.eq_one fun q => Or.inr (hg q))
    (fun τ hτ => hξ0 ▸ hκ'.single q₀ fun q hq => Or.inr (hunr q hq τ hτ)) ?_ hZ' ?_
  · rw [hQ', hQ]
    constructor
    · rintro ⟨q', hq'⟩
      rcases hcases q' with rfl | ⟨q, rfl⟩
      · exact Or.inr hq'
      · exact Or.inl ⟨q, hP' q ▸ hq'⟩
    · rintro (⟨q, hq⟩ | hq)
      · exact ⟨em q, (hP' q).symm ▸ hq⟩
      · exact ⟨q₀, hq⟩
  · have e1 := congrArg π (hκ' g)
    have e2 := hκ g
    have hπξ : ∀ q, π (ξ (em q)) = a₀ q * t := fun q => by
      by_cases hq : q = q₁
      · rw [hq, hξ1, h2, haK q₁ ⟨_, le_rfl, rfl⟩, zero_mul]
      · rw [hξ q hq, hπj]
    have e3 : π (∏ q, (1 + ξ q) ^ (Multiplicative.toAdd (d (P' q) g)).val) =
        ∏ q, (1 + a₀ q * t) ^ (Multiplicative.toAdd (d (P q) g)).val := by
      simp only [map_prod, map_pow, map_add, map_one]
      rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fin.prod_univ_castSucc]
      have e4 : π (ξ (.inr (Fin.last n))) = 0 := by rw [← h1, ← hξ0]
      rw [e4, add_zero, one_pow, mul_one]
      congr 1 <;> refine Finset.prod_congr rfl fun c _ => ?_
      · rw [← hπξ, ← hP']; rfl
      · rw [← hπξ, ← hP']; rfl
    rw [map_mul, map_one, e3] at e1
    exact (left_inv_eq_right_inv e2 (by rw [mul_comm]; exact e1))
  · have e1 := hκ'.single (g := σ) (em q₁) fun q' hq' => by
      rcases hcases q' with rfl | ⟨q, rfl⟩
      · exact Or.inr hdσ
      · by_cases hq : q ∈ K
        · exact Or.inl (by rw [hξ q (fun h => hq' (congrArg em h)), haK q hq, zero_mul, map_zero])
        · exact Or.inr (by rw [hP']; exact ((hmem σ).1 hσL).2 q hq)
    have e2 : d (P' (em q₁)) σ = Multiplicative.ofAdd 1 := by
      have := (hSt'.2.2 (Fin.last n)).2 ⟨n, hn⟩ σ hNew.2.2.2.2.2.1
      rwa [if_pos (by simp)] at this
    have : Fact (1 < X.l i ^ M) := ⟨Nat.one_lt_pow (by omega) hp.one_lt⟩
    rwa [hξ1, e2, toAdd_ofAdd, ZMod.val_one, pow_one] at e1
  · have e1 := (φ' : _ →+* B).map_det Φ'
    rw [RingHom.coe_coe, ← hF', hφ', GlobalTheory.T.aeval_eq_zero_low_coeff_three_nilpotents _ _ _ (j t) x₁ x₂ (2 * (e + 1) * w + 2) (2 * D.R.r) ξ F'
      (by rw [← map_pow, htK, map_zero]) h11 h22 hξ3 (fun u hu => hK' _ (hcon u hu))] at e1
    exact e1.symm
end GlobalTheory.NewPrime
