-- Prove2me | solution 2 for GlobalTheory.DatUniq.exists_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T00:00:35.975674+00:00
-- url     : https://prove2.me/submissions/a1d77716-b3b0-4af0-9242-808cfa9a3ac4

import Mathlib
import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_c6.hex_66.Def_Formalism_LocalToGlobal_ProjectiveLattices_LatPAddRight
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_da.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepLaws
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_80.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProperOfSubsingleton
import Definitions.hex_70.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDegenerationDataAlgebraicPointModel
import Definitions.hex_b9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPelUnifPsiCoord
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_bb.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCompleteNormalSubringJoin
import Definitions.hex_dd.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordOfIsPullDegId
import Definitions.hex_a6.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenOfRangeGenericSubset
import Definitions.hex_bc.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericPointMemModuliOfMeetsAbelianLocus
import Definitions.hex_98.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DegenerationDataCoordsNeZeroLatticesIsomorphic
import Theorems.hex_ba.hex_b1.Thm_GlobalTheory_DatUniq_polAt_of_unif
import Theorems.hex_22.hex_fa.Thm_GlobalTheory_DatUniq_polAt_pull
import Theorems.hex_bf.hex_08.Thm_GlobalTheory_DatUniq_norm_unit
import Theorems.hex_15.hex_f0.Thm_GlobalTheory_DatUniq_vPsiAt_eq
import Theorems.hex_12.hex_0f.Thm_GlobalTheory_DatUniq_exists_pull
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_6b.hex_e2.Thm_GlobalTheory_AbelianPartLift_main
import Theorems.hex_7e.hex_8f.Thm_GlobalTheory_AddClosure_main
import Theorems.hex_71.hex_84.Thm_GlobalTheory_AddCoeff_main
import Theorems.hex_1a.hex_34.Thm_GlobalTheory_AddEig_main
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_0d.hex_a9.Thm_GlobalTheory_BXOf_main
import Theorems.hex_82.hex_00.Thm_GlobalTheory_Balanced_main
import Theorems.hex_25.hex_44.Thm_GlobalTheory_BaseExpansionExists_exists_pull
import Theorems.hex_fe.hex_46.Thm_GlobalTheory_BaseExpansionExists_main
import Theorems.hex_6c.hex_c9.Thm_GlobalTheory_BiextTriv_main
import Theorems.hex_c5.hex_02.Thm_GlobalTheory_BoxExpansion_main
import Theorems.hex_95.hex_8f.Thm_GlobalTheory_BoxFamScalar_main
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_CharacterSumInverse_main
import Theorems.hex_3a.hex_ea.Thm_GlobalTheory_ClosedFibreTerm_main
import Theorems.hex_6d.hex_93.Thm_GlobalTheory_CommPairing_exists_pull
import Theorems.hex_40.hex_28.Thm_GlobalTheory_CommutatorPairing_exists_pull
import Theorems.hex_12.hex_e3.Thm_GlobalTheory_CompleteBaseExpansion_main
import Theorems.hex_03.hex_ee.Thm_GlobalTheory_ConvFE_noeth
import Theorems.hex_9d.hex_cf.Thm_GlobalTheory_ConvOfProd_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_64.hex_d6.Thm_GlobalTheory_EndAlg_exists_pull
import Theorems.hex_e8.hex_a3.Thm_GlobalTheory_EquivDesc_main
import Theorems.hex_16.hex_ae.Thm_GlobalTheory_ExactTerm_main
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_05.hex_4f.Thm_GlobalTheory_FamDimension_main
import Theorems.hex_50.hex_83.Thm_GlobalTheory_FamInt_exists_pull
import Theorems.hex_1e.hex_20.Thm_GlobalTheory_FieldModel_spMap_comp
import Theorems.hex_06.hex_6d.Thm_GlobalTheory_FiniteFlatKilled_main
import Theorems.hex_29.hex_b5.Thm_GlobalTheory_FiniteOnePoint_main
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_33.hex_ae.Thm_GlobalTheory_GenericFibreSections_exists_pull
import Theorems.hex_7a.hex_d9.Thm_GlobalTheory_GermDiv_main
import Theorems.hex_6d.hex_18.Thm_GlobalTheory_IntegralCoord_main
import Theorems.hex_9e.hex_30.Thm_GlobalTheory_IntegralExpansionLocal_main
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_1f.hex_37.Thm_GlobalTheory_IntegralExpansion_main
import Theorems.hex_67.hex_0d.Thm_GlobalTheory_IotaInj_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_04.hex_91.Thm_GlobalTheory_IsoLimit_main
import Theorems.hex_45.hex_16.Thm_GlobalTheory_KeyIota_main
import Theorems.hex_a1.hex_0c.Thm_GlobalTheory_LevelOneIdeal_main
import Theorems.hex_47.hex_5a.Thm_GlobalTheory_LevelVanishing_main
import Theorems.hex_fa.hex_a2.Thm_GlobalTheory_LiftTest_main
import Theorems.hex_f0.hex_c3.Thm_GlobalTheory_LocTriv_main
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_a1.hex_1c.Thm_GlobalTheory_MulSupp_main
import Theorems.hex_0a.hex_09.Thm_GlobalTheory_NilpotentLift_main
import Theorems.hex_9e.hex_4e.Thm_GlobalTheory_NullExp_main
import Theorems.hex_df.hex_3c.Thm_GlobalTheory_PELOfUnif_main
import Theorems.hex_7a.hex_06.Thm_GlobalTheory_PhiValue_main
import Theorems.hex_d0.hex_03.Thm_GlobalTheory_PsiCoordLocal_main
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_49.hex_ed.Thm_GlobalTheory_PsiScalUnit_main
import Theorems.hex_f7.hex_2e.Thm_GlobalTheory_PsiZero_main
import Theorems.hex_0f.hex_60.Thm_GlobalTheory_PullGenG_main
import Theorems.hex_de.hex_3a.Thm_GlobalTheory_PullInt_main
import Theorems.hex_94.hex_82.Thm_GlobalTheory_PullIntegral_main
import Theorems.hex_2d.hex_ea.Thm_GlobalTheory_QBox_main
import Theorems.hex_66.hex_0a.Thm_GlobalTheory_RatioVal_main
import Theorems.hex_bc.hex_cc.Thm_GlobalTheory_RedTotal_main
import Theorems.hex_de.hex_8e.Thm_GlobalTheory_SameCoord_exists_equiv_psiCoord
import Theorems.hex_a6.hex_ac.Thm_GlobalTheory_SecPullIso_exists_pull
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_d4.hex_67.Thm_GlobalTheory_SectionLimit_exists_pull
import Theorems.hex_5e.hex_86.Thm_GlobalTheory_SectionsProduct_main
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_84.hex_80.Thm_GlobalTheory_SmoothLimit_main
import Theorems.hex_63.hex_e1.Thm_GlobalTheory_SpreadSec_exists_pull
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_81.hex_53.Thm_GlobalTheory_TauValues_main
import Theorems.hex_1b.hex_3d.Thm_GlobalTheory_ThetaEigen_main
import Theorems.hex_aa.hex_5e.Thm_GlobalTheory_ThetaIrred_main
import Theorems.hex_31.hex_39.Thm_GlobalTheory_ThetaLin_main
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_81.hex_e8.Thm_GlobalTheory_TorusLift_main
import Theorems.hex_05.hex_fd.Thm_GlobalTheory_TorusQuotLift_main
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_17.hex_5c.Thm_GlobalTheory_TwistBC_main
import Theorems.hex_1a.hex_89.Thm_GlobalTheory_UT_AdicValSum_main
import Theorems.hex_d8.hex_ea.Thm_GlobalTheory_UT_CoefVal_main
import Theorems.hex_73.hex_7f.Thm_GlobalTheory_UT_EndBaseChange_exists_pull
import Theorems.hex_4d.hex_d6.Thm_GlobalTheory_UT_EndBaseChange_main
import Theorems.hex_49.hex_5a.Thm_GlobalTheory_UT_EndTors_main
import Theorems.hex_c4.hex_95.Thm_GlobalTheory_UT_OLinEnd_main
import Theorems.hex_b9.hex_51.Thm_GlobalTheory_UT_OLinTors_main
import Theorems.hex_1b.hex_db.Thm_GlobalTheory_UT_ProdConv_main
import Theorems.hex_1a.hex_e6.Thm_GlobalTheory_UT_PullDescent_main
import Theorems.hex_03.hex_71.Thm_GlobalTheory_UT_PullExp_main
import Theorems.hex_b5.hex_e8.Thm_GlobalTheory_UT_SmallPoint_main
import Theorems.hex_f3.hex_7e.Thm_GlobalTheory_UT_SmallZero_main
import Theorems.hex_b7.hex_66.Thm_GlobalTheory_UU_BoxSec_main
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_57.hex_f1.Thm_GlobalTheory_UU_Eqv_main
import Theorems.hex_dd.hex_34.Thm_GlobalTheory_UU_ExpExt_main
import Theorems.hex_5c.hex_f9.Thm_GlobalTheory_UU_ExpFUniq_main
import Theorems.hex_ca.hex_e3.Thm_GlobalTheory_UU_FESection_main
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_93.hex_43.Thm_GlobalTheory_UU_IntGen_main
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0b.hex_e5.Thm_GlobalTheory_UU_PointImage_main
import Theorems.hex_76.hex_92.Thm_GlobalTheory_UU_RedAdd_main
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_f6.hex_37.Thm_GlobalTheory_UU_RedOnto_main
import Theorems.hex_e0.hex_e2.Thm_GlobalTheory_UU_SchurConst_main
import Theorems.hex_87.hex_e1.Thm_GlobalTheory_UU_TorPtEx_main
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_9d.hex_2b.Thm_GlobalTheory_UU_Transl_main
import Theorems.hex_3b.hex_f0.Thm_GlobalTheory_UU_Weight_main
import Theorems.hex_c5.hex_c6.Thm_GlobalTheory_UU_exists_pull
import Theorems.hex_9f.hex_ec.Thm_GlobalTheory_UnifAfterExt_exists_generic_square
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_4f.hex_35.Thm_GlobalTheory_UnitBallFree_main
import Theorems.hex_21.hex_56.Thm_GlobalTheory_UnitSec_exists_pull
import Theorems.hex_30.hex_ec.Thm_GlobalTheory_ValuedPrincipal_main
import Theorems.hex_57.hex_40.Thm_GlobalTheory_VeryAmplePow_exists_pull
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_2a.hex_48.Thm_GlobalTheory_WeightTwo_main
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_89.hex_52.Thm_GlobalTheory_exists_complete_normal_subring_join
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_28.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_projProper
import Theorems.hex_69.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubCancel
import Theorems.hex_d9.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabCancel
import Theorems.hex_1d.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabPull
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_90.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_cubePull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open Formalism.MainNotions.DIV.Cons (SCF intO)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DatUniq
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {Dw : Datum H} {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {Y : Model Xo c β} {p : ℕ} {C : SCF p} {P : PointsOfFlagModel.PtC Y C}
namespace GlobalTheory.DatUniq
theorem _root_.solution (hp : p.Prime) (A A₀ : DatAt Y P) [IsDiscreteValuationRing A₀.R] (hfin : Finite (ResidueField A₀.R))
    (hinj : Function.Injective A₀.f) :
    ∃ e : A.Ylat ≃ₗ[𝓞 E] A₀.Ylat, ∀ a b, A₀.beta (e a) (e b) = A.beta a b := by
  have := A₀.complete
  have hpn : ‖(p : ↥C.S)‖ < 1 := by
    rw [C.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  obtain ⟨S, _, hN, hI, hc, hf, hg, h1, hm⟩ := GlobalTheory.exists_complete_normal_subring_join A.R { V := A₀.R } ↥C.S
    ((intO ↥C.S).subtype.comp A.f) ((intO ↥C.S).subtype.comp A₀.f) p hp hpn hfin A.noeth A.complete
    (fun a => (A.f a).2) A.f_loc (fun a => (A₀.f a).2) A₀.f_loc
  let φ : A.R →+* S := ((intO ↥C.S).subtype.comp A.f).codRestrict S hf
  let φ₀ : A₀.R →+* S := ((intO ↥C.S).subtype.comp A₀.f).codRestrict S hg
  let i : S →+* intO ↥C.S := S.subtype.codRestrict (intO ↥C.S) h1
  have hi : Function.Injective i := fun a b h => Subtype.ext (congrArg (fun z : intO ↥C.S => (z : ↥C.S)) h)
  have hdom : IsDominant (spMap i) := by
    refine ⟨?_⟩
    have := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical i).2
      (by rw [(RingHom.injective_iff_ker_eq_bot i).1 hi]; exact bot_le)
    exact this
  have hpr : IsProper Y.s := projProper O Y.X Y.s Y.proj
  have hsep : Y.X.IsSeparated := ⟨by rw [← terminal.comp_from Y.s]; infer_instance⟩
  have hξ : spMap φ ≫ A.ι = spMap φ₀ ≫ A₀.ι := by
    refine ext_of_isDominant (spMap i) ?_
    rw [← Category.assoc, ← Category.assoc, ← spMap_comp, ← spMap_comp]
    exact A.fac.trans A₀.fac.symm
  obtain ⟨t, ⟨m⟩⟩ : ∃ t : SAB H (Sp S), Nonempty (SABMap t Y.t (spMap φ ≫ A.ι)) := by
    obtain ⟨_, _, _, _, _, m, -⟩ := sabPull Out.CubePf.cubePull (spMap φ ≫ A.ι) Y.t
    exact ⟨_, ⟨m⟩⟩
  obtain ⟨n, -⟩ := sabCancel pullCubCancel E H _ _ _ _ _ _ _ _ A.m m
  obtain ⟨n₀, -⟩ := sabCancel pullCubCancel E H _ _ _ _ _ _ _ _ A₀.m (hξ ▸ m)
  obtain ⟨k, -⟩ := sabCancel pullCubCancel E H _ _ _ _ _ _ _ (𝟙 _) n ((Category.id_comp (spMap φ)).symm ▸ n)
  obtain ⟨gam, hsq⟩ := GlobalTheory.UnifAfterExt.exists_generic_square φ₀ fun a b h =>
    hinj (Subtype.ext (congrArg (fun z : S => (z : ↥C.S)) h))
  have hpol := polAt_pull n₀ (polAt_of_unif A₀.U) (jK S) gam hsq.symm
  obtain ⟨U, e, he⟩ := exists_pull A S hN hI hc h1 hm φ rfl t n hpol
  obtain ⟨U₀, e₀, he₀⟩ := exists_pull A₀ S hN hI hc h1 hm φ₀ rfl t n₀ hpol
  obtain ⟨d, hd⟩ := GlobalTheory.SameCoord.exists_equiv_psiCoord E H S t t k U U₀ hN hI hc
  have key : ∀ χ, vPsiAt A₀.U.D.toPre ((intO ↥C.S).subtype.comp A₀.f) p (((e.trans d).trans e₀.symm) χ) =
      vPsiAt A.U.D.toPre ((intO ↥C.S).subtype.comp A.f) p χ := fun χ => by
    rw [← he, ← he₀, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.trans_apply]
    obtain ⟨r, hr, -⟩ := (GlobalTheory.PsiCoordLocal.main S U.D hI (e χ)).1
    obtain ⟨u, hu⟩ := hd _ r hr
    rw [vPsiAt_eq hI U₀.D S.subtype h1 p hu, vPsiAt_eq hI U.D S.subtype h1 p hr, map_mul, norm_mul,
      norm_unit S.subtype h1, one_mul]
  refine ⟨(e.trans d).trans e₀.symm, fun a b => ?_⟩
  rw [DatAt.beta, DatAt.beta, betaAt, betaAt, ← map_add, key, key, key]
end GlobalTheory.DatUniq
