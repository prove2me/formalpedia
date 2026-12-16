-- Prove2me | solution 1 for GlobalTheory.RowKFix.Tens.sum_om_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:37:43.91646+00:00
-- url     : https://prove2.me/submissions/f062f5dc-6af8-4a66-8bf3-b7e5a02417c7

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_36.hex_38.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MovY
import Definitions.hex_10.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteReproducingOfSubmodule
import Definitions.hex_49.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VecOfEqIntertwiner
import Definitions.hex_2e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepPairFixesFlippedTensorSum
import Theorems.hex_c4.hex_57.Thm_GlobalTheory_RowKFix_Tens_sum_prod_functional_eq
import Theorems.hex_a0.hex_26.Thm_GlobalTheory_RowKFix_Tens_selfDual_last
import Theorems.hex_6e.hex_05.Thm_GlobalTheory_RowKFix_Tens_keep_pair
import Theorems.hex_5d.hex_2b.Thm_GlobalTheory_RowKFix_Tens_vT_ne_zero
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_69.hex_40.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_sum
import Theorems.hex_89.hex_15.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sum
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_d0.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_sum
import Theorems.hex_86.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Good_sum
import Theorems.hex_3b.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_sum
import Theorems.hex_18.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_sum
import Theorems.hex_5d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_sum
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_b6.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sum
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_db.hex_b7.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_sum
import Theorems.hex_9b.hex_73.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_sum
import Theorems.hex_e8.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_sum
import Theorems.hex_11.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_sum
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_ac.hex_cd.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_sum
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_7b.hex_0a.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_sum
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_fe.hex_4f.Thm_Formalism_PairingDivisionLocalBalance_GeV_sum
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_11.hex_33.Thm_GlobalTheory_DoubleCosetComm_InDC_theta
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_bd.hex_a3.Thm_GlobalTheory_MultMem_LinOn_sum
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_0d.hex_2b.Thm_GlobalTheory_ProdThetaConj_ConjPair_sum
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_be.hex_21.Thm_GlobalTheory_RowVertexInv_FactorTheta_om_theta_eq
import Theorems.hex_54.hex_03.Thm_GlobalTheory_RowVertexInv_FactorTheta_scalar_ne_zero
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_3b.Thm_GlobalTheory_ThetaAlgebraic_Gen_sum
import Theorems.hex_96.hex_df.Thm_GlobalTheory_ThetaAlgebraic_Good_sum
import Theorems.hex_48.hex_28.Thm_GlobalTheory_ThetaConj_CjF_sum
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_91.hex_05.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_sum
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_5f.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_I2_TorusAtDataPf_proj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RowKFix GlobalTheory.RowKFix.Tens
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
namespace GlobalTheory.RowKFix.Tens
theorem _root_.solution {W : G.Weil} (ρ : RealMatch W) (t : T) {e : AE D} (hee : e * e = e) (hinf : infPart D e = 0)
    (τ : SchRow G × SchDown G t →₀ ℂ) (φ : SchRow G × SchDown G t → SchRow G × SchDown G t)
    (hloc : ∀ d ∈ τ.support, (∀ i : Fin D.R.m, IsLocVec W (.chi i D.R.m) e (ρ.vX i D.R.m) ((φ d).1 i) (d.1 i)) ∧
      ∀ j : Fin D.R.m, IsLocVec W (.mu t D.R.m j) e (ρ.vT D.R.m j) ((φ d).2 j) (d.2 j))
    (h : Pts G) (hh : ∀ i, Lev.finE (G.V (.grid D.R.m i)) (h i) ∈ G.levMax (.grid D.R.m i)) (c : Fin D.R.m → ℂ)
    (hc : ∀ i : Fin D.R.m, W.om (.mu t D.R.m i) (h i, h (i + 1)) (ρ.vT D.R.m i) = c i • ρ.vT D.R.m i)
    (hsum : ∀ (x : RowPt G) (y : ∀ i : Fin D.R.m, WO (G.V (.grid D.R.m i)) (G.V (.grid D.R.m (i + 1)))),
      (τ.sum fun d a => a * ((∏ n, (φ d).1 n (x n)) * ∏ i : Fin D.R.m, c i * (φ d).2 i (actO _ _ (h i)⁻¹ (h (i + 1))⁻¹ (y i)))) =
        τ.sum fun d a => a * ((∏ n, (φ d).1 n (x n)) * ∏ i, (φ d).2 i (y i)))
    (y : RowPt G) (v : ∀ i : Fin D.R.m, WO (G.V (.grid D.R.m i)) (G.V (.grid D.R.m (i + 1)))) :
    (τ.sum fun d x => x * ((∏ n, d.1 n (y n)) * ∏ i : Fin D.R.m, W.om (.mu t D.R.m i) (h i, h (i + 1)) (d.2 i) (v i))) =
      τ.sum fun d x => x * ((∏ n, d.1 n (y n)) * ∏ i, d.2 i (v i)) := by
  classical
  let P : ∀ (p : Pair T) (f₀ : WO (G.pS p) (G.pT p) → ℂ), ((WO (G.pS p) (G.pT p) → ℂ) →ₗ[ℂ] (WO (G.pS p) (G.pT p) → ℂ)) → Prop :=
    fun p f₀ => IsPlaceModel W.ψ (symplO _ _) (heisO W.ψ _ _) e
      (latO (G.pS p) (G.pT p) (G.latS p : Set _) (G.latT p : Set _) fun _ => True) 1 f₀
  have hP : ∀ (p : Pair T) (f₀ f₁ f : WO (G.pS p) (G.pT p) → ℂ), IsLocVec W p e f₀ f₁ f →
      P p f₀ (Classical.epsilon (P p f₀)) ∧ f = Classical.epsilon (P p f₀) f₁ := fun p f₀ f₁ f hf =>
    have hs := Classical.epsilon_spec hf.2.1
    ⟨hs, hf.2.2 _ hs⟩
  have key := sum_prod_functional_eq
    (X := fun n : Fin D.R.m => WO (G.pS (.chi n D.R.m : Pair T)) (G.pT (.chi n D.R.m : Pair T)))
    (Y := fun i : Fin D.R.m => WO (G.V (.grid D.R.m i)) (G.V (.grid D.R.m (i + 1))))
    (fun n => LinearMap.proj (y n) ∘ₗ Classical.epsilon (P (.chi n D.R.m) (ρ.vX n D.R.m)))
    (fun i => LinearMap.proj (v i) ∘ₗ Classical.epsilon (P (.mu t D.R.m i) (ρ.vT D.R.m i))) τ
    (fun d => (φ d).1) (fun d => (φ d).1)
    (fun d i => c i • fun u => (φ d).2 i (actO _ _ (h i)⁻¹ (h (i + 1))⁻¹ u)) (fun d => (φ d).2) hsum
  have hrow : ∀ d ∈ τ.support, ∀ n : Fin D.R.m, d.1 n (y n) =
      (LinearMap.proj (y n) ∘ₗ Classical.epsilon (P (.chi n D.R.m) (ρ.vX n D.R.m))) ((φ d).1 n) := fun d hd n =>
    congrFun (hP _ _ _ _ ((hloc d hd).1 n)).2 _
  refine Eq.trans (Finsupp.sum_congr fun d hd => ?_) (key.trans (Finsupp.sum_congr fun d hd => ?_))
  · refine congrArg _ (congrArg₂ _ (Finset.prod_congr rfl fun n _ => hrow d hd n) (Finset.prod_congr rfl fun i _ => ?_))
    have hl := (hloc d hd).2 i
    exact congrFun (GlobalTheory.RowVertexInv.FactorTheta.om_theta_eq (W.om_is (.mu t D.R.m i) ⟨le_rfl, i.2⟩) hee hinf
      (selfDual_last i.2.le) (selfDual_last (i := i + 1) i.2) (ρ.vT_is t D.R.m i le_rfl i.2).2.theta (h i, h (i + 1))
      (keep_pair i.2 _ _ (hh _) (hh _))
      (GlobalTheory.RowVertexInv.FactorTheta.scalar_ne_zero (p := .mu t D.R.m i) _ (vT_ne_zero ρ t i.2) (hc i)) (hc i)
      (hP _ _ _ _ hl).1 hl.2) (v i)
  · refine congrArg _ (congrArg₂ _ (Finset.prod_congr rfl fun n _ => (hrow d hd n).symm) (Finset.prod_congr rfl fun i _ => ?_))
    exact (congrFun (hP _ _ _ _ ((hloc d hd).2 i)).2 (v i)).symm
end GlobalTheory.RowKFix.Tens
