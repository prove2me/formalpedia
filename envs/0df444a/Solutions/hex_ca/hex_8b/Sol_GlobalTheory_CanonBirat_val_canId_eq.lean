-- Prove2me | solution 1 for GlobalTheory.CanonBirat.val_canId_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T21:00:02.13402+00:00
-- url     : https://prove2.me/submissions/3a1c8061-5c58-4c76-b909-3de4d3a3548a

import Mathlib
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_8e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CuspIso
import Definitions.hex_e2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WellChosen
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_f3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeSpectrumDualNumberEq
import Definitions.hex_b7.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalPtAppLEOfComp
import Definitions.hex_df.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJacobianSectionIsUnitGermOfLocalIso
import Definitions.hex_05.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralSmoothProjectiveModificationOfNonempty
import Definitions.hex_cb.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBijectiveStalkMapOverDvrPoint
import Definitions.hex_9a.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GermMemRangeStalkOfPullbackMulLocalIso
import Definitions.hex_7d.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalModificationKsIsoSec
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_3a.hex_55.Thm_GlobalTheory_Adelic_le_iff_ptOf_mem
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_c0.hex_40.Thm_GlobalTheory_CanonLB_isUnit_jacobian_iff
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_a3.hex_e8.Thm_GlobalTheory_CompHS_FrameAt_eq_ptY
import Theorems.hex_5f.hex_d4.Thm_GlobalTheory_CompHS_canId_val_mul_det
import Theorems.hex_a5.hex_8a.Thm_GlobalTheory_CompHS_evalPt_appLE_of_comp
import Theorems.hex_fc.hex_37.Thm_GlobalTheory_CompHS_exists_isFrame_dOn
import Theorems.hex_99.hex_0e.Thm_GlobalTheory_CompHS_exists_tanLift
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_b2.hex_42.Thm_GlobalTheory_FlagTan_IsTanFrame_isDef
import Theorems.hex_e4.hex_dd.Thm_GlobalTheory_FlagTan_IsVert_isDef
import Theorems.hex_1f.hex_83.Thm_GlobalTheory_FlagTan_KSIso_exists_isTanFrame
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_8b.hex_7e.Thm_GlobalTheory_FormTies_ProductsShort_mem
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_96.hex_b7.Thm_GlobalTheory_HilbertSamuel_Data_MulStable_mem
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_3f.hex_3d.Thm_GlobalTheory_SS_Translates_Ext_div
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_1b.hex_f1.Thm_GlobalTheory_SectionCount_PolyHom_div
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_c0.hex_f4.Thm_GlobalTheory_UT_PrimPull_CoefPull_off
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_78.hex_42.Thm_GlobalTheory_WeightGen_HasGen_div
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_83.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_F_evalPt
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.HermTools GlobalTheory.Adelic GlobalTheory.CompHS GlobalTheory.CovTop
open GlobalTheory.AllWt (Psi wtOf cuspOn latOn normOn petOn GoodOn GoodW bergOn framesOn)
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.FlagTan (dimFlag)
open GlobalTheory.HSApp
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CanonBirat
open GlobalTheory.Vanishing.H0 GlobalTheory.TangentOrigin GlobalTheory.TopForm GlobalTheory.MorJac GlobalTheory.Cartier
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {Y : Model Xo c (RingHom.id c.F)} {X : FlagCover Y} {Z : Comp Xo c}
namespace GlobalTheory.CanonBirat
theorem _root_.solution
    (hKS : ∀ (K : Type) [Field K] [Algebra c.F K] (y : FrPt Xo c K), GlobalTheory.FlagTan.KSIso (GlobalTheory.FlagTan.psiSet H) y)
    (M₀ M : Modif (str₀ X Z) (U₀ X Z) (dimFlag Dw)) (τ : M.X ⟶ M₀.X) (hτ : τ ≫ M₀.σ = M.σ) (ω₀ : CanId M₀) (ω : CanId M)
    {L : Type} [Field L] (z : Sp L ⟶ M.X) (i : M₀.K.bundle.ι) (j : M.K.bundle.ι) (k : X.F.J) (ho : ⊤ ≤ z ⁻¹ᵁ M.off)
    (ho₀ : ⊤ ≤ (z ≫ τ) ⁻¹ᵁ M₀.off)
    (hj : ⊤ ≤ z ⁻¹ᵁ (LB.div M.K.bundle ((L₀ X Z (GlobalTheory.FlagTan.kap Dw)).pull M.σ)).U (j, flagIdx M _ k))
    (hi : ⊤ ≤ (z ≫ τ) ⁻¹ᵁ (LB.div M₀.K.bundle ((L₀ X Z (GlobalTheory.FlagTan.kap Dw)).pull M₀.σ)).U (i, flagIdx M₀ _ k)) (u : L)
    (hu : ∀ (V : M₀.X.Opens) (hV : V ≤ M₀.K.bundle.U i) (W : M.X.Opens) (hW : W ≤ M.K.bundle.U j) (h : W ≤ τ ⁻¹ᵁ V)
      (g : Fin (dimFlag Dw) → Γ(M₀.X, V)) (hz : ⊤ ≤ z ⁻¹ᵁ W) (hzV : ⊤ ≤ (z ≫ τ) ⁻¹ᵁ V),
      evalPt z W hz (M.K.jacobian j hW fun a => τ.appLE V W h (g a)) =
        evalPt (z ≫ τ) V hzV (M₀.K.jacobian i hV g) * u) :
    H0.val (B := LB.div M.K.bundle ((L₀ X Z (GlobalTheory.FlagTan.kap Dw)).pull M.σ)) z (j, flagIdx M _ k) ho hj ω.ω =
      H0.val (B := LB.div M₀.K.bundle ((L₀ X Z (GlobalTheory.FlagTan.kap Dw)).pull M₀.σ)) (z ≫ τ) (i, flagIdx M₀ _ k) ho₀ hi ω₀.ω *
        u := by
  have eF : τ ≫ toFlag M₀ = toFlag M := by rw [toFlag, ← Category.assoc, hτ]
  have e₀ : (z ≫ τ) ≫ toFlag M₀ = z ≫ toFlag M := by rw [Category.assoc, eF]
  have hU : ⊤ ≤ (z ≫ M.σ) ⁻¹ᵁ U₀ X Z := fun s _ => by
    have := ho (Set.mem_univ s)
    rw [M.off_eq] at this
    exact this
  have hF : ⊤ ≤ (z ≫ toFlag M) ⁻¹ᵁ flagOpen X := hU
  have hk : ⊤ ≤ (z ≫ toFlag M) ⁻¹ᵁ X.F.U k := fun s _ =>
    (((common₀ X Z).pull M.σ).mem _ _ _).1 (hj (Set.mem_univ s)).2
  have hk₀ : ⊤ ≤ ((z ≫ τ) ≫ toFlag M₀) ⁻¹ᵁ X.F.U k := e₀ ▸ hk
  obtain ⟨inst, hch⟩ := exists_chartFr _ hF
  obtain ⟨Q, hQ⟩ := hch k hk
  have hQ₀ : X.F.ChartFr k ((z ≫ τ) ≫ toFlag M₀) hk₀ Q := by
    have key : ∀ (p q : Sp L ⟶ X.YY) (_ : p = q) (hp : ⊤ ≤ p ⁻¹ᵁ X.F.U k) (hq : ⊤ ≤ q ⁻¹ᵁ X.F.U k),
        X.F.ChartFr k p hp Q → X.F.ChartFr k q hq Q := by
      rintro p _ rfl _ _ hh; exact hh
    exact key _ _ e₀.symm hk hk₀ hQ
  obtain ⟨v, hv⟩ := (hKS L Q).exists_isTanFrame
  have e : z ≫ toFlag M = X.ptY Q := GlobalTheory.FlagMod.FlagCover.eq_ptY hQ.lies
  choose zv hzv hzO using fun b => exists_tanLift M (hv.isDef b) e ho
  have hzv₀ : ∀ b, (zv b ≫ τ) ≫ toFlag M₀ = X.ptY (v b) := fun b => by rw [Category.assoc, eF, hzv]
  have hpi : ptOf (z ≫ τ) ∈ M₀.K.bundle.U i := ((le_iff_ptOf_mem _ _).1 hi).1
  obtain ⟨V, f, hx, hf⟩ := exists_isFrame_dOn M₀.str (dimFlag Dw) (ptOf (z ≫ τ))
  obtain ⟨O, hO, hxO, hOV⟩ := Opens.isBasis_iff_nbhd.1 M₀.X.isBasis_affineOpens
    (show ptOf (z ≫ τ) ∈ V ⊓ M₀.K.bundle.U i from ⟨hx, hpi⟩)
  have hOV' : O ≤ V := hOV.trans inf_le_left
  have hOi : O ≤ M₀.K.bundle.U i := hOV.trans inf_le_right
  let g : Fin (dimFlag Dw) → Γ(M₀.X, O) := fun a => resG M₀.X hOV' (f a)
  have hun : IsUnit (M₀.K.jacobian i hOi g) := (M₀.K.isUnit_jacobian_iff i hO hOi g).2 (by
    have := hf.res hO hOV'
    rwa [resForm_dOn] at this)
  have hzO₀ : ⊤ ≤ (z ≫ τ) ⁻¹ᵁ O := (le_iff_ptOf_mem _ _).2 hxO
  have hzW : ⊤ ≤ z ⁻¹ᵁ (M.K.bundle.U j ⊓ τ ⁻¹ᵁ O) := fun s hs => ⟨(hj hs).1, hzO₀ hs⟩
  have hvO : ∀ b, ⊤ ≤ (zv b ≫ τ) ⁻¹ᵁ O := fun b s hs => (hzO b _ hzW hs).2
  have a₀ := canId_val_mul_det M₀ ω₀ Q v hv (z ≫ τ) (fun b => zv b ≫ τ) i k O hOi g hzO₀ hvO hk₀ ho₀ hi hQ₀ hzv₀
  have a := canId_val_mul_det M ω Q v hv z zv j k _ inf_le_left (fun a => τ.appLE O _ inf_le_right (g a)) hzW
    (fun b => hzO b _ hzW) hk ho hj hQ hzv
  have hm : (Matrix.of fun a b => (evalPt (zv (tanOrd Dw b)) _ (hzO _ _ hzW) (τ.appLE O _ inf_le_right (g a))).snd) =
      Matrix.of fun a b => (evalPt (zv (tanOrd Dw b) ≫ τ) O (hvO _) (g a)).snd :=
    Matrix.ext fun a b => congrArg TrivSqZeroExt.snd (evalPt_appLE_of_comp _ _ _ _ _ _ _ _)
  rw [hm, hu O hOi _ inf_le_left inf_le_right g hzW hzO₀, ← a₀] at a
  have hd : (Matrix.of fun a b => (evalPt (zv (tanOrd Dw b) ≫ τ) O (hvO _) (g a)).snd).det ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at a₀
    exact (hun.map (evalPt (z ≫ τ) O hzO₀)).ne_zero a₀.symm
  exact mul_right_cancel₀ hd (a.trans (mul_right_comm _ _ _))
end GlobalTheory.CanonBirat
