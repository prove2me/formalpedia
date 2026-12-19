-- Prove2me | Theorems.hex_06.hex_cb.Thm_GlobalTheory_LevCmp_exists_choice
-- name    : GlobalTheory.LevCmp.exists_choice
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T18:47:16.66159+00:00
-- url     : https://prove2.me/theorems/06cbf4ba-d945-5f05-8be0-946933fc3079
-- title:
--   Lev Cmp: exists choice
-- statement:
--   The Lev Cmp construction uses the exists choice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StatementCOfCasselmanWallach.lean#L280-L350
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StatementCOfCasselmanWallach.lean#L280-L350

import Mathlib
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_6b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsHecke
import Definitions.hex_27.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChoiceSideOfTwistedStatement
import Definitions.hex_60.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceHeckeOperatorScalarOnSpherical
import Definitions.hex_6e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupTiedOfMuIsW
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_b8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemParahoricOfScalarActionOnRamifiedParahoricForStatement
import Definitions.hex_90.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceEqOfAutomorphismMapsParahoricStatement
import Definitions.hex_af.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdditiveCharacterEqOfCommonUnipotentLevelEigenveStatement
import Definitions.hex_56.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterSplitPlaceComponentUniqueStatement
import Definitions.hex_1e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProductLevelEqOfLocalAgreementStatement
import Definitions.hex_be.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpperParahoricLowerDetUnitAndSuperdiagIntegralStatement
import Definitions.hex_96.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsClassTrivialStabiliserAtTypePlaceStatement
import Definitions.hex_88.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAlgebraicModularFormOfTrivialStabiliStatement
import Definitions.hex_c7.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpectedShapeLevelIntegralAndUnipotentAtTypePlacStatement
import Definitions.hex_00.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypePlacesUnionRamifiedPlacesFiniteStatement
import Definitions.hex_ca.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalUnitCharacterNontrivialStatement
import Definitions.hex_c6.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankAlgebraicModularFormsComplexificationStatement
import Definitions.hex_4f.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProductLevelDefiniteFormsRealisationAtTwistStatement
import Definitions.hex_0a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodPlacesAllStatesStatement
import Definitions.hex_1c.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BadPlacesSubOfAdmissibleTwistStatement
import Definitions.hex_1f.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideReadHeckeOfAdmissibleTwistStatement
import Definitions.hex_77.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceOfAdmissibleTwistStatement
import Definitions.hex_ea.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JointEtaOfAdmissibleTwistStatement
import Definitions.hex_d6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellWeightOfAdmissibleTwistStatement
import Definitions.hex_76.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistConductorsAvoidExcludedPrimesStatement
import Definitions.hex_13.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGaloisCharacterOfFiniteOrderHeckeCharacterStatement
import Definitions.hex_4f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaloisCharacterAntiRamifiedExactlyStatement
import Definitions.hex_6c.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRingClassGroupDescentOfCoeffFieldTwistStatement
import Definitions.hex_ec.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingClassGroupDescentsDifferByPowerPrimeToLStatement
import Definitions.hex_c4.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistReadingInducesSideEmbeddingFixedFieldStatement
import Definitions.hex_bd.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsComplexEmbeddingReadingFractionRingOverCoeStatement
import Definitions.hex_a2.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StatementCOfCasselmanWallach
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_04.hex_59.Thm_Formalism_IndefR_FWT_OMDat_exists_choice
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_a9.hex_74.Thm_Formalism_L2_Col_IsOver_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_6e.hex_39.Thm_Formalism_L2_SG_Pf_admitted_c1
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_d1.hex_87.Thm_Formalism_MainNotions_G_Joints_F6_c1
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_d9.hex_11.Thm_Formalism_MainNotions_N_K_Norm_IsConjM_comp
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_4e.hex_1c.Thm_GlobalTheory_AdIsom_SameAt_conj
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_08.hex_b9.Thm_GlobalTheory_AutFin_Acts_comp
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_BesselChar_Unip_conj
import Theorems.hex_e6.hex_5c.Thm_GlobalTheory_CM_HermSq_IsSumOfNorms_comp
import Theorems.hex_4b.hex_b0.Thm_GlobalTheory_Chain_LiftReg_Tame_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_f8.hex_c1.Thm_GlobalTheory_FockAnalytic_OneStep_comp
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_0d.hex_d7.Thm_GlobalTheory_HasLogGrowth_comp
import Theorems.hex_dd.hex_0a.Thm_GlobalTheory_HolDict_HolFn_conj
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_60.hex_dc.Thm_GlobalTheory_IsLogBoundedScalar_comp
import Theorems.hex_6c.hex_c9.Thm_GlobalTheory_IsLogBounded_comp
import Theorems.hex_7f.hex_f5.Thm_GlobalTheory_IsLogBounded_conj
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_4f.hex_48.Thm_GlobalTheory_KeyFam_LamIs_comp
import Theorems.hex_d0.hex_ee.Thm_GlobalTheory_KeyFam_SameLam_IsProd_comp
import Theorems.hex_ad.hex_fe.Thm_GlobalTheory_LastSteps_Good_comp
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_0a.hex_59.Thm_GlobalTheory_LevelPlaces_places
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_1a.hex_8c.Thm_GlobalTheory_MatChain_Tan_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_9a.hex_c9.Thm_GlobalTheory_NRows_Inputs_c1
import Theorems.hex_3a.hex_7a.Thm_GlobalTheory_PartDims_places
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_e5.hex_36.Thm_GlobalTheory_QNormal_IntHom_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_c1.hex_cc.Thm_GlobalTheory_RowLev_Inhab_exists_choice
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_e9.hex_95.Thm_GlobalTheory_ShFam_Descent_BM_comp
import Theorems.hex_89.hex_26.Thm_GlobalTheory_ShFam_Descent_Val_comp
import Theorems.hex_d2.hex_84.Thm_GlobalTheory_SiegelPointUnique_TriplePB_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_06.hex_f0.Thm_GlobalTheory_SmVec_GelfScalar_LinAdjOn_comp
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_b5.hex_ec.Thm_GlobalTheory_SumHecke_IsoIdem_conj
import Theorems.hex_75.hex_66.Thm_GlobalTheory_SymLiftFrame_exists_choice
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_ThetaConj_IsLat_conj
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_5e.hex_38.Thm_GlobalTheory_Triple_Reading_Induces_resChar
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_69.hex_85.Thm_GlobalTheory_TrueGeo_ExtConj_conj
import Theorems.hex_06.hex_98.Thm_GlobalTheory_TwistChoice_exists_choice
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_52.hex_1e.Thm_GlobalTheory_isoTransvection_conj
import Theorems.hex_68.hex_c2.Thm_P2M_GlobalTheory_CMPrimeIdele_Comparison__conj_82669e03c325
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08
import Theorems.hex_e6.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_c1
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
open Formalism.AUTREP (GAf)
open Neutral.B1 (Ideles)
open GlobalTheory.HeckeGal (Gab IsGlobalArtin)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open GlobalTheory.LevCmp
open GlobalTheory.TwistChoice (Reading ReadsAt)
noncomputable section
open GlobalTheory GlobalTheory.LevCmp
variable {D : D7}

theorem GlobalTheory.LevCmp.exists_choice (hP : PrN) (hG : IsGalois ℚ ↥D.LL0) (hE : IsEmpty D.nd.Loc) (cf : CharFrame D) (M : MtFam D) (X : NExpTied D)
    (F : TwFrameC D) (xi : D.what₂.Tup → HChar D.host.E) (χ : D.what₂.places.Pl → HChar D.host.E)
    (Q : D.what₂.places.Pl → Finset (PlE D.host)) (k : D.what₂.places.Pl → ℕ) (s : D.what₂.places.Pl → D.ntw.Tw)
    (hs : ∀ v, ∃ b, ReadsAt (s v) b v) (c1 : ∀ v, s (D.what₂.places.conj v) = s v)
    (htp : ∀ C : NChoice D, C.Q = Q → ∃ tp : TupTied D cf C, tp.xi = xi ∧ tp.psi = χ)
    (h1 : ∀ v, IsPsi (H := D.host) (D.what₂.places.resChar v) (Q v) (χ v))
    (h2 : ∀ v, (χ v).OrderDvd (D.what₂.places.resChar v ^ k v))
    (h3 : ∀ v, ∃ z : D.what₂.LL, IsPrimitiveRoot z (D.what₂.places.resChar v ^ k v))
    (h4 : ∀ v, ¬ TwistedAt D v → Q v = ∅) (h5 : ∀ v, Disjoint (Q v) (D.ntw.S0 (s v)))
    (h6 : ∀ v v', (∀ x ∈ D.LL0, 0 ≤ D.what₂.places.val v x ↔ 0 ≤ D.what₂.places.val v' x) → k v = k v' ∧ χ v = χ v')
    (h7 : ∀ v, χ (D.what₂.places.conj v) = χ v ∧ k (D.what₂.places.conj v) = k v)
    (h8 : ∀ v b (ψ : G D.host.E D.nd.Om →* (D.ntw.Ok (s v) (k v))ˣ) (hA : NX.AdmTw D (s v) (k v) (Q v) ψ) (j : Fin D.R.m),
      TwistedAt D v → D.ntw.l (s v) = D.what₂.places.resChar v → IntegralHeckeForms.TwOK (s v) (k v) (Q v) ψ → ∀ e, SideRead (s v) b (k v) e →
      ReadsHecke e ψ (χ v) →
      LevEq (mtAt M v j).J (mtAt M v j).χ (cell X b hA j).J (cx e (cell X b hA j).χ) ∧ CellWt (mtAt M v j) X b hA j e) :
    ∃ (C : NChoice D) (tp : TupTied D cf C), tp.xi = xi ∧ tp.psi = χ ∧ C.Q = Q ∧ C.k' = k ∧ ChoiceSide D cf M X C tp ∧
      (∀ v, IntegralHeckeForms.TwOK (C.twI v) (C.k' v) (C.Q v) ((C.psi' v).comp (D.ntw.art (C.twI v) (C.Q v)))) ∧ C.twI = s := by sorry
