-- Prove2me | solution 1 for GlobalTheory.DetLine.FlatMul.isFlatAt_of_eq_perVal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:52:42.725923+00:00
-- url     : https://prove2.me/submissions/cd83ef8e-4f83-42bc-ad6a-b980cb2bf913

import Mathlib
import Definitions.hex_6c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFramedChartSnc
import Definitions.hex_ef.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSectionOfChg
import Definitions.hex_1d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDerivAt0CompLinear
import Definitions.hex_5f.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigFrameMatch
import Definitions.hex_e6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerValMulWedgeCoord
import Definitions.hex_e7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVecEquiv
import Definitions.hex_30.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexPointsComponentSamePeriodSpaceStatement
import Definitions.hex_d5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStalkFactor
import Definitions.hex_03.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPeriodsInFrameOffBoundary
import Definitions.hex_99.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodLinearAlgebraHodgeSequenceExact
import Definitions.hex_9e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HorizontalCoordinateLatticeIsometryDetOne
import Definitions.hex_7f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFlatOfConstMulPeriodDeterminant
import Theorems.hex_3a.hex_13.Thm_GlobalTheory_DetLine_FlatMul_exists_lev
import Theorems.hex_48.hex_1f.Thm_GlobalTheory_DetLine_FlatMul_exists_data
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_5c.hex_80.Thm_GlobalTheory_ArcPointDescent_exists_data
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_00.hex_00.Thm_GlobalTheory_DetLine_perVal_isLev
import Theorems.hex_e6.hex_4e.Thm_GlobalTheory_DetLine_perVal_mul_wedgeCoord
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_8b.hex_e2.Thm_GlobalTheory_FieldPull_exists_data
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_FlagData_exists_data
import Theorems.hex_bd.hex_ab.Thm_GlobalTheory_FlatDegreeCompare_IsUnder_surjective
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_10.hex_94.Thm_GlobalTheory_HTLat_OmegaRank_Corr_comp
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_c2.hex_28.Thm_GlobalTheory_IntegralGt_exists_lev
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_d7.hex_ec.Thm_GlobalTheory_ShFam_HorIso_perVal_isom
import Theorems.hex_f7.hex_8d.Thm_GlobalTheory_ShFam_Hor_Mark_Marks_trans
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_d3.hex_cd.Thm_GlobalTheory_T_complexPoints_component_same_periodSpace
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_38.hex_d5.Thm_GlobalTheory_ZH_PowSec_exists_data
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HermitianCompactForm GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.DetLine
open GlobalTheory GlobalTheory.DetLine GlobalTheory.DetLine.FlatMul
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Geo.Tor.Host E} {D : Datum H} {l : Level H}
variable {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
namespace GlobalTheory.DetLine.FlatMul
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (U : (Xo.XF c).Opens) (τ : E →+* ℂ) (e : c.F →+* ℂ) (g : ℕ) (en : Fin g ≃ Pad.Letter D) (Fu : Fam Xo c e en) (x : ∀ i, Hor.Idx D τ → (Fu.Di i).La) (hm : Fin Fu.n → Matrix (Hor.Idx D τ) (Hor.Idx D τ) E) (σb : RuleY Y) (σ : RuleU Xo c) (κ : ℂ) (B : GlobalTheory.ProjVar.Var c.F) (io : B.X ⟶ gen Y), IsClosed (U : Set (Xo.XF c)) → IsOpenImmersion io → Set.range io = compactOf Y U → io ≫ genStr Y = B.str → τ (H.rt : E) = H.rt0 → (∀ i, IsPerBasis (Fu.Di i) (x i) (hm i)) → Restricts Y U τ σb σ → (∀ (a : CxFr Y e) v w i Q, Per Fu a i Q → FrY Y (compactOf Y U) τ e a.1.1 v w → Match τ a.2 v w → σb ℂ a.1.1 v w = κ * perVal c e τ (x i) (hm i) Q) → IsFlatAt Xo c U τ σ e := by
  intro E _ _ _ H D l Xo c O _ β Y U τ e g₀ en Fu x hm σb σ κ B io hU hio hr hs hτ hx hres hval
    y y' v w v' w' hf hf' o o' m m' g g' u u' Hm Hm' χ χ' φ V W₀ V' W₀' z Δ Δ' hAH hAH' hφ a1 a2 a3 a4 hΔ hΔ'
  obtain ⟨i, P₀, P, W, Q, p1, p2, p3, p4, p5, p6, p7⟩ := exists_data Fu hτ hx hres hval hf m hAH a1 a2
  obtain ⟨i', P₀', P', W', Q', q1, q2, q3, q4, q5, q6, q7⟩ := exists_data Fu hτ hx hres hval hf' m' hAH' a3 a4
  obtain rfl : i = i' := GlobalTheory.T.complexPoints_component_same_periodSpace E H D l Xo c O β Y U e g₀ _ Fu i i' P₀ P₀' y y' B io hU hio hr hs hf.1 hf'.1
    hf.2.1 hf'.2.1 p1 q1 p2 q2
  obtain ⟨gm, hlev, hgm⟩ := exists_lev hφ (Fu.t_surj i) p3 q3
  have hiso : IsIsom (Fu.Di i) gm := fun a b => by
    have := hφ.2.2.1 (P a) (P b)
    rw [hgm, hgm, p4.2.2.2.1, q4.2.2.2.1] at this
    exact_mod_cast this
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := q4
  have hpd : PerData c e (Fu.Di i) Hm' (P'.comp gm.toLinearMap.toAddMonoidHom) W'
      (Q'.comp gm.toLinearMap.toAddMonoidHom) :=
    ⟨r1, r2, by rw [← r3]; exact congrArg _ (gm.surjective.range_comp P'), fun a b => (r4 _ _).trans (congrArg _ (hiso a b)),
      r5, fun a => r6 _, fun a b k => (congrArg (Q' · k) (gm.map_smul a b)).trans (r7 a _ k)⟩
  have key := perVal_mul_wedgeCoord E H D l c e τ (Fu.Di i) (x i) (hm i) g g' Hm Hm' P _ W W' Q _ φ V W₀ V' W₀' z Δ Δ'
    hτ (hx i) p4 hpd p6 (HorIso.perVal_isom E H D l c e _ τ _ _ Q' gm (hx i) q6 hiso).1 hgm p5 q5 hΔ hΔ'
  rw [perVal_isLev (hx i) q6 hiso hlev] at key
  rw [p7, q7, _root_.mul_assoc, key, _root_.mul_assoc]
end GlobalTheory.DetLine.FlatMul
