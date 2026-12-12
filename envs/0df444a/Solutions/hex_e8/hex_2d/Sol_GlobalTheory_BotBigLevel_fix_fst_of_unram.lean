-- Prove2me | solution 1 for GlobalTheory.BotBigLevel.fix_fst_of_unram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T08:54:29.355482+00:00
-- url     : https://prove2.me/submissions/30f408fb-724c-4e1e-9198-d78e7ef92b22

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_8f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinPt
import Definitions.hex_50.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomTriangleLevelFixesVector
import Definitions.hex_94.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardLatticeDoubleCosetClassesStabilisers
import Definitions.hex_4f.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BottomExistsIntegrable
import Definitions.hex_24.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfDefinite
import Definitions.hex_26.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomTriangleThetaEval
import Theorems.hex_64.hex_0b.Thm_GlobalTheory_BotBigLevel_stdFst_actO
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_08.hex_21.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_neg
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_b8.hex_ce.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_neg
import Theorems.hex_26.hex_47.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_neg
import Theorems.hex_67.hex_15.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Bdd_neg
import Theorems.hex_92.hex_f5.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_neg
import Theorems.hex_25.hex_62.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_neg
import Theorems.hex_a9.hex_c2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_neg
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_a2.hex_b2.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_neg
import Theorems.hex_b1.hex_28.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_one_mem
import Theorems.hex_8f.hex_e0.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_neg
import Theorems.hex_62.hex_78.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_neg
import Theorems.hex_6d.hex_66.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_neg
import Theorems.hex_74.hex_59.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_neg
import Theorems.hex_8e.hex_86.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_neg
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ad.hex_82.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_neg
import Theorems.hex_96.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_neg
import Theorems.hex_99.hex_7a.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_neg
import Theorems.hex_78.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_neg
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_bc.hex_ca.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_neg
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_0d.hex_bb.Thm_Formalism_L2_Col_BasePi_coe_ne_zero
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_b8.hex_08.Thm_Formalism_L2_Ker_TorS_neg
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_bd.hex_87.Thm_Formalism_L2_Th1_A_IsDer_neg
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_d4.hex_5e.Thm_Formalism_L2_Th1_F_EndoZ_T_neg
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_d2.hex_d7.Thm_Formalism_MainNotions_BridgeCSB_Fil_neg
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_94.hex_2a.Thm_GlobalTheory_BotFinLevel_detIdl_one
import Theorems.hex_f9.hex_a4.Thm_GlobalTheory_BotFinLevel_keeps_latHat
import Theorems.hex_7c.hex_1c.Thm_GlobalTheory_BotFinLevel_prod_detIdl
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_11.hex_33.Thm_GlobalTheory_DoubleCosetComm_InDC_theta
import Theorems.hex_b0.hex_5d.Thm_GlobalTheory_FunObj_Good_under_injOn
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_b4.hex_bf.Thm_GlobalTheory_LatStabScalar_om_eq_prod_splitFac
import Theorems.hex_4f.hex_90.Thm_GlobalTheory_LatStab_mem_latO_iff_actO_mem
import Theorems.hex_aa.hex_1d.Thm_GlobalTheory_LevelPlaces_under_injOn
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_18.hex_e1.Thm_GlobalTheory_PlaceDatum_idemSum_mul_self
import Theorems.hex_6d.hex_b1.Thm_GlobalTheory_PlaceDatum_infPart_idemSum
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_01.hex_89.Thm_GlobalTheory_PlaceVec_idemSum_mul_self
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_66.hex_66.Thm_GlobalTheory_SchrMove_smul_om_eq
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_ae.hex_cd.Thm_GlobalTheory_SeeSaw_WeilLines_charUnram_inv
import Theorems.hex_37.hex_e2.Thm_GlobalTheory_SeeSaw_WeilLines_charUnram_mul
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_77.hex_9a.Thm_GlobalTheory_StabLatInv_mem_latO_iff_actO_mem
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_StepData_IntM_neg
import Theorems.hex_70.hex_ae.Thm_GlobalTheory_StepData_MaxM_intM
import Theorems.hex_98.hex_37.Thm_GlobalTheory_StepData_MaxM_neg
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_6b.hex_6d.Thm_P2M_GlobalTheory_RowTest_isSelfDualC_neg__1cab4d25fceb
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_24.hex_c2.Thm_PI_PolynomialProperness_GN_one_mem
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_61.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_neg
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset MeasureTheory
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open Formalism.DivisionValues (vw)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.NormSum (Pair Tup)
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.BotBigLevel
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter GlobalTheory.RowVacScalar Formalism.L2.DIV GlobalTheory.BotFinLevel
open Formalism.IndefR.Fin.LevelGroupLemmas.Lat (frG intM)
variable {D : D7}
local notation "OO" => Formalism.L2.Herm.intAf D.host.F D.host.E
namespace GlobalTheory.BotBigLevel
theorem _root_.solution {T : Type} {A A' WW : HSp D} {X : Tri T A A' WW} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
    {α β : T → ((Formalism.L2.Theta.AE D)ˣ →* Circle)} {νH : T → Formalism.L2.Host.HChar D.host.E} {S : T → Finset (Pl D.host.E)}
    (hX : X.Is ψ θ α β νH S) (s : T)
    (hu : ∀ v : HeightOneSpectrum (𝓞 D.host.F), (∀ w ∈ S s, w.under (𝓞 D.host.F) ≠ v) →
      CharUnramAt D (α s) v ∧ CharUnramAt D (β s) v)
    {k : Formalism.L2.Theta.GA D A} (hk1 : k ∈ GfC A) (hk2 : Lev.finE A k ∈ St X.rA.β) : X.ω s (k, 1) (X.f s) = X.f s := by
  have hW : IsWeilDatumO ψ (GlobalTheory.Grid.neg A) WW (β s) (β s / α s) ((X.ω s).toSgn true) := hX.weil s
  have hA : IsSelfDualC (GlobalTheory.Grid.neg A) X.rA.Λ := GlobalTheory.RowTest.isSelfDualC_neg' hX.rigA.1
  set k' : Formalism.L2.Theta.GA D (GlobalTheory.Grid.neg A) := (GlobalTheory.Grid.ofSgn true A).symm k with hk'
  have hk1' : k' ∈ GfC (GlobalTheory.Grid.neg A) := hk1
  have hk2' : Lev.finE (GlobalTheory.Grid.neg A) k' ∈ St X.rA.β := hk2
  have he := hX.idem s
  have hee : X.e s * X.e s = X.e s := GlobalTheory.PlaceDatum.idemSum_mul_self he
  have hP : ∀ w ∈ S s, Formalism.L2.NTheta.IsIdemAt (idemAt w) w := fun w hw => by
    obtain ⟨⟨es, hes, -⟩, -⟩ := he
    exact Classical.epsilon_spec (p := fun e : Formalism.L2.Theta.AE D => Formalism.L2.NTheta.IsIdemAt e w) ⟨es w, hes w hw⟩
  have h1 : Lev.finE WW 1 ∈ St X.rW.β := by rw [map_one]; exact one_mem _
  have hv := GlobalTheory.LatStabScalar.om_eq_prod_splitFac hW hA hX.rigW.1 (S s) hP (GlobalTheory.LevelPlaces.under_injOn he)
    (fun v hv => ⟨(hu v hv).2, by
      rw [div_eq_mul_inv]
      exact GlobalTheory.SeeSaw.WeilLines.charUnram_mul (hu v hv).2 (GlobalTheory.SeeSaw.WeilLines.charUnram_inv (hu v hv).1)⟩)
    k' hk1' 1 (one_mem _) (keeps_latHat (S := GlobalTheory.Grid.neg A) hX.rigA.2.1 hk2') (keeps_latHat hX.rigW.2.1 h1) X.vac
    hX.isVac.2.theta hX.isVac.2.lat
  have hc : (∏ w ∈ S s, ((splitFacO (β s) (β s / α s) (detIdl (idemAt w) (GlobalTheory.Grid.neg A) k')
      (detIdl (idemAt w) WW 1) : Circle) : ℂ)) = (((α s / β s) (detIdl (X.e s) (GlobalTheory.Grid.neg A) k') : Circle) : ℂ) := by
    rw [← prod_detIdl he hP, map_prod]
    rw [show ∀ f : Pl D.host.E → Circle, ((∏ w ∈ S s, f w : Circle) : ℂ) = ∏ w ∈ S s, (f w : ℂ) from
      fun f => map_prod Circle.coeHom f (S s)]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [splitFacO, detIdl_one, map_one, mul_one, MonoidHom.div_apply, MonoidHom.div_apply, inv_div]
  rw [hc] at hv
  have key := GlobalTheory.SchrMove.smul_om_eq D ψ (GlobalTheory.Grid.neg A) WW X.rA.Λ X.rW.Λ _ _ _ hW hA hX.rigW.1 (X.e s)
    hee (GlobalTheory.PlaceDatum.infPart_idemSum he) k' 1
    (GlobalTheory.StabLatInv.mem_latO_iff_actO_mem D (GlobalTheory.Grid.neg A) WW _ _ _ _ hA hX.rigW.1 hX.rigA.2.1 hX.rigW.2.1 k' 1 hk2' h1)
    X.vac _ (X.f s) _ _ hX.isVac.2.theta (hX.fst s) (Circle.coe_ne_zero _) hv
    (stdFst_actO (α s / β s) he (X.ideal S s) (GlobalTheory.Grid.neg A) WW X.rA.β X.rW.β hk2')
  exact smul_right_injective _ (Circle.coe_ne_zero _) key
end GlobalTheory.BotBigLevel
