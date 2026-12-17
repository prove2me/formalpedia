-- Prove2me | solution 1 for GlobalTheory.RegSo.homAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T22:38:49.522256+00:00
-- url     : https://prove2.me/submissions/477abf4a-b670-4857-8325-e2a7b6eddc62

import Mathlib
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotRelZero
import Definitions.hex_22.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedThetaIntegralValue
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_af.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousSingleAt
import Definitions.hex_32.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslatesEqPrimFrameLat
import Definitions.hex_a3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareTriple
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_37.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConstOfPolConst
import Definitions.hex_97.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodSplitPlaceTranslationActsThroughWeil
import Definitions.hex_20.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodPlaceTranslateCombinationLatticeIndica
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_e8.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitBasisWittModelEquivariantStatement
import Definitions.hex_e1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawDoublingIntegralIdentity
import Theorems.hex_dc.hex_95.Thm_GlobalTheory_RegSo_mem_range_emb_of_conjU_mem_UAt
import Theorems.hex_0b.hex_9d.Thm_GlobalTheory_RegSo_mem_GfC_of_mem_range
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_38.hex_03.Thm_Formalism_ELL_VeluCoordinateMaps_mem
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_6a.hex_ff.Thm_Formalism_FourierDecayAlt_P_B2x2_map_ne_zero
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_57.hex_63.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_mem
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_27.hex_8f.Thm_Formalism_IndefR_Fin_cA_cA
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_89.hex_e4.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_Test_herm
import Theorems.hex_12.hex_56.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_G0_herm
import Theorems.hex_1d.hex_da.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Cc_gram_det_ne
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_0d.hex_2f.Thm_Formalism_L2_Host_IsDelta_unitary
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_c8.hex_44.Thm_Formalism_L2_Theta_gram_det_ne
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e1.hex_e7.Thm_GlobalTheory_AutFunCounterexample_gram_det_ne
import Theorems.hex_c6.hex_eb.Thm_GlobalTheory_BigCell_e1
import Theorems.hex_6f.hex_8d.Thm_GlobalTheory_BigNZ_Fam_mem
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_a8.hex_92.Thm_GlobalTheory_DoublingEv_IsTame_comp
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_29.hex_d3.Thm_GlobalTheory_Eis_Conv_Bdd_comp
import Theorems.hex_57.hex_e5.Thm_GlobalTheory_FinPl_SplitApprox_cA_cA
import Theorems.hex_8b.hex_7e.Thm_GlobalTheory_FormTies_ProductsShort_mem
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_d4.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SymplecticTensorMeasures_cA_cA
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_81.hex_24.Thm_GlobalTheory_JointHarm_Sph_gram
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_ad.hex_fe.Thm_GlobalTheory_LastSteps_Good_comp
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_cb.hex_c8.Thm_GlobalTheory_LevelHalf_gram_det_ne
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_8b.hex_c6.Thm_GlobalTheory_Mem_Chr_IsDelta_unitary
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_4f.hex_e4.Thm_GlobalTheory_MovedIdem_cA_cA
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_15.hex_76.Thm_GlobalTheory_Orb_IsTestArchG_mem
import Theorems.hex_65.hex_6d.Thm_GlobalTheory_OrientedAdjoint_gram_det_ne
import Theorems.hex_8e.hex_4e.Thm_GlobalTheory_PairCoords_cA_cA
import Theorems.hex_07.hex_21.Thm_GlobalTheory_PlaceModel_IsBichar_neg_mul
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_ea.hex_7c.Thm_GlobalTheory_Published_JacquetShalikaRigidity_unitary
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_e5.hex_36.Thm_GlobalTheory_QNormal_IntHom_comp
import Theorems.hex_1c.hex_bd.Thm_GlobalTheory_RatAut_IsRat_mem
import Theorems.hex_f0.hex_91.Thm_GlobalTheory_RatAut_IsRat_unitary
import Theorems.hex_b3.hex_b7.Thm_GlobalTheory_RegAt_mem_range_emb_of_conjU_mem_UAt
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_6d.hex_9f.Thm_GlobalTheory_RootExch_cA_cA
import Theorems.hex_2d.hex_96.Thm_GlobalTheory_RouteCoords_gram_det_ne
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_21.hex_3b.Thm_GlobalTheory_SmoothAutCheck_gram_det_ne
import Theorems.hex_ee.hex_6d.Thm_GlobalTheory_SplitCentral_cA_cA
import Theorems.hex_d7.hex_71.Thm_GlobalTheory_SplitDualLat_cA_cA
import Theorems.hex_e2.hex_21.Thm_GlobalTheory_SplitGLLift_at_liftMat
import Theorems.hex_90.hex_6b.Thm_GlobalTheory_SplitGLLift_map_one_add_piW
import Theorems.hex_f3.hex_14.Thm_GlobalTheory_SplitGLLift_map_one_add_piW_comp
import Theorems.hex_83.hex_83.Thm_GlobalTheory_SplitGLLift_unitary
import Theorems.hex_c5.hex_b7.Thm_GlobalTheory_SplitOnto_cA_cA
import Theorems.hex_77.hex_c3.Thm_GlobalTheory_SplitOnto_gram_det_ne
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_54.hex_63.Thm_GlobalTheory_ThK_Adapt_cA_cA
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_87.hex_f2.Thm_GlobalTheory_TwistDual_gram_det_ne
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_2f.hex_0c.Thm_GlobalTheory_VacInert_cA_cA
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_39.hex_42.Thm_PI_TermsAtPtFiniteW_LeviW_gram
import Theorems.hex_a6.hex_8a.Thm_PI_TwNormLat_W_herm
import Theorems.hex_61.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_GS_hcc
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm GlobalTheory.SquareAgree
open GlobalTheory.FunObj GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames ValuativeRel
open GlobalTheory.WeilM GlobalTheory.AdelicU
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.VacAny
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.RegSo
open GlobalTheory.SplitGLLift
namespace GlobalTheory.RegSo
theorem _root_.solution : ∀ {D : D7} (W₁ : HSp D) {a : ℕ} (Γ : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Geo D.sp.cm.sig a W₁.rank)
    (hJ : Γ.V'.J = (-1 : D.host.E) • W₁.gram), IsCMExt D.host.F D.host.E D.sp.cm.sig →
    (∀ i j, D.sp.cm.sig (Γ.V'.J j i) = Γ.V'.J i j) →
    ∀ (v : HeightOneSpectrum (𝓞 D.host.F)) (t : D.host.E →ₐ[D.host.F] Fv D.host.F v),
    ∃ K : GL (Fin W₁.rank) (Fv D.host.F v) →* GA D W₁, ∀ g,
      K g ∈ GfC W₁ ∧ K g ∈ Set.range (GlobalTheory.AdelicU.emb D.sp.cm.sig W₁.gram v) ∧
      GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.conjU W₁ (-1) hJ (K g) ∈ GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.UAt D.sp.cm.sig Γ.V' (evFin D.host.F v) ∧
      (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.mat (GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.conjU W₁ (-1) hJ (K g))).map (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.piW t) = g.val ∧
      (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.mat (GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.conjU W₁ (-1) hJ (K g))).map (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.piW (t.comp D.sp.cm.sig)) =
        (Γ.V'.J.map t)⁻¹ * ((g⁻¹ : GL _ _).val)ᵀ * Γ.V'.J.map t := by
  intro D W₁ a Γ hJW hcm herm v t
  have hJ : IsUnit (Γ.V'.J.map t).det := by
    rw [isUnit_iff_ne_zero]
    have e1 : (Γ.V'.J.map t).det = t Γ.V'.J.det := by
      rw [AlgHom.map_det]; rfl
    rw [e1, hJW, Matrix.det_smul]
    rw [map_ne_zero]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Formalism.L2.Theta.gram_det_ne _)
  let N₀ : GL (Fin W₁.rank) (Fv D.host.F v) →* Matrix (Fin W₁.rank)
      (Fin W₁.rank) (AF D.host.F ⊗[D.host.F] D.host.E) :=
    (oneAdd (liftMat hcm t)).comp (pairHom (Γ.V'.J.map t) hJ)
  let N : GL (Fin W₁.rank) (Fv D.host.F v) →* GL (Fin W₁.rank)
      (AF D.host.F ⊗[D.host.F] D.host.E) :=
    (Matrix.GeneralLinearGroup.map (Formalism.L2.Theta.cA D)).comp N₀.toHomUnits
  have hU := fun g => unitary hcm t Γ.V'.J herm hJ g

  have hcc : ∀ g, ((N₀ g).map (Formalism.L2.Theta.cA D)).map (Formalism.L2.Theta.cA D) = N₀ g := fun g =>
    Matrix.ext fun a b => Formalism.L2.Theta.cA_cA _
  have mem : ∀ g, N g ∈ Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.HR (AF D.host.F) D.sp.cm.sig W₁.gram := by
    intro g
    have hU' : (N₀ g)ᵀ * Γ.V'.J.map (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.inclR (F := D.host.F) (AF D.host.F)) *
        (N₀ g).map (Formalism.L2.Theta.cA D) = Γ.V'.J.map (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.inclR (F := D.host.F) (AF D.host.F)) := hU g
    have hJi : Γ.V'.J.map (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.inclR (F := D.host.F) (AF D.host.F)) =
        -GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.incM W₁.gram := by
      show GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.incM Γ.V'.J = _
      rw [hJW, GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.incM_smul, map_neg, map_one, neg_one_smul]
    rw [hJi, Matrix.mul_neg, Matrix.neg_mul, neg_inj] at hU'
    show (((N₀ g).map (Formalism.L2.Theta.cA D)).map (Formalism.L2.Theta.cA D))ᵀ *
        GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.incM W₁.gram * (N₀ g).map (Formalism.L2.Theta.cA D) =
      GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.incM W₁.gram
    rw [hcc]
    exact hU'
  refine ⟨N.codRestrict _ mem, fun g => ?_⟩
  have hmat : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.mat (GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.conjU _ (-1) hJW (N.codRestrict _ mem g)) = N₀ g := hcc g
  have hN₀ : N₀ g = 1 + liftMat hcm t (pairHom (Γ.V'.J.map t) hJ g - 1) := rfl
  have hAt : GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.conjU W₁ (-1) hJW (N.codRestrict _ mem g) ∈
      GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.UAt D.sp.cm.sig Γ.V' (evFin D.host.F v) := by
    show GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.At (evFin D.host.F v) (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.mat _ - 1)
    erw [hmat]
    rw [hN₀, add_sub_cancel_left]
    exact at_liftMat hcm t _
  have hR := mem_range_emb_of_conjU_mem_UAt W₁ Γ.V' (-1) hJW v _ hAt
  refine ⟨?_, hR, hAt, ?_, ?_⟩
  · exact mem_GfC_of_mem_range W₁ v _ hR
  · erw [hmat]
    rw [hN₀, map_one_add_piW]
    exact add_sub_cancel _ _
  · erw [hmat]
    rw [hN₀, map_one_add_piW_comp]
    exact add_sub_cancel _ _
end GlobalTheory.RegSo
