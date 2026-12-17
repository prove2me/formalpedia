-- Prove2me | solution 1 for GlobalTheory.UPoinc.ExactWeight.exists_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:32:58.315752+00:00
-- url     : https://prove2.me/submissions/a0e0c39f-eeb6-4f2c-a95f-e884f56343ed

import Mathlib
import Definitions.hex_14.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGenLab
import Definitions.hex_ec.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WeightSpaceValuesIntegralTorsionBoundShortestVec
import Definitions.hex_07.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormThetaConstantLePrimitiveGeneratorScale
import Definitions.hex_67.hex_62.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SectionValueAtTorsionPointEqSumTerms
import Definitions.hex_f2.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValueAtFormalTorsion
import Definitions.hex_52.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaConstantValuationsUnitsEveryCoset
import Definitions.hex_54.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UTorsClosed
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_4a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightPartAttainsBoundUniqueShortestVector
import Theorems.hex_a0.hex_f9.Thm_GlobalTheory_UPoinc_ExactWeight_coef_proj
import Theorems.hex_5a.hex_6f.Thm_GlobalTheory_UPoinc_ExactWeight_pull_term
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_AffineThickening_Lifts_pow
import Theorems.hex_ca.hex_1e.Thm_GlobalTheory_AffineThickening_Lifts_zero
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_83.hex_1b.Thm_GlobalTheory_AmpleSpan_IsRatio_unique
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_ArcPull_IsFibreIso_zero
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_ArcTransport_GtRel_unique
import Theorems.hex_5d.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_unique
import Theorems.hex_a3.hex_e2.Thm_GlobalTheory_CM_Ell_HasPeriod_unique
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_fd.hex_bb.Thm_GlobalTheory_CompRat_Acts_pt_add
import Theorems.hex_e1.hex_0e.Thm_GlobalTheory_CompRat_Acts_pt_over
import Theorems.hex_48.hex_11.Thm_GlobalTheory_ConstFam_IsFETranslate_unique
import Theorems.hex_07.hex_e2.Thm_GlobalTheory_ConstFam_SecThrough_unique
import Theorems.hex_6f.hex_37.Thm_GlobalTheory_EndCalc_Rep_unique
import Theorems.hex_44.hex_02.Thm_GlobalTheory_Ex_NumD_Hom_Rel_pow
import Theorems.hex_04.hex_1d.Thm_GlobalTheory_Ex_OneGen_ThG_unique
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_ce.hex_e5.Thm_GlobalTheory_Ex_TwNest_Mult_pow
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_e1.hex_54.Thm_GlobalTheory_FormalPoint_HasCoords_unique
import Theorems.hex_48.hex_af.Thm_GlobalTheory_FormalPoint_IsPointOf_unique
import Theorems.hex_34.hex_7e.Thm_GlobalTheory_FormalValue_IsTau_unique
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_0d.hex_0e.Thm_GlobalTheory_FrameCmp_Ind_unique
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_eb.hex_b7.Thm_GlobalTheory_FrameGen_Rel_unique
import Theorems.hex_0c.hex_55.Thm_GlobalTheory_FrameGen_TraitBasis_unique
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_75.hex_73.Thm_GlobalTheory_FramedBaseChange_unique
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_c8.hex_6d.Thm_GlobalTheory_HeckeTate_IsPart_unique
import Theorems.hex_c8.hex_ee.Thm_GlobalTheory_HolHom_IsDerivAt_unique
import Theorems.hex_32.hex_79.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LogarithmicDifferentialCharacter_HasPeriod_unique
import Theorems.hex_13.hex_a8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_Presents_unique
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_95.hex_82.Thm_GlobalTheory_IsRatioFamily_unique
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_65.hex_fb.Thm_GlobalTheory_KeyVia_Via_unique
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_35.hex_66.Thm_GlobalTheory_MapToProj_Propor_unique
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_fe.hex_74.Thm_GlobalTheory_PerfectPairing_Val_mul_left
import Theorems.hex_bc.hex_b4.Thm_GlobalTheory_PerfectPairing_Val_unique
import Theorems.hex_2e.hex_97.Thm_GlobalTheory_Poinc_Setup_isUnit_level
import Theorems.hex_5f.hex_87.Thm_GlobalTheory_QBox_SV_unique
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_bb.hex_da.Thm_GlobalTheory_RelExp_HolAt_pow
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_97.hex_0c.Thm_GlobalTheory_RigidGeneric_Agr_zero
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_30.hex_29.Thm_GlobalTheory_SS_ArcInf_Red_unique
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_08.hex_f7.Thm_GlobalTheory_SS_FrobLB_Fix_pow
import Theorems.hex_15.hex_b9.Thm_GlobalTheory_SS_GI_Via_unique
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_0a.hex_f3.Thm_GlobalTheory_SecGlue_Can_unique
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_13.hex_a5.Thm_GlobalTheory_SecRingIso_Corresp_unique
import Theorems.hex_74.hex_bd.Thm_GlobalTheory_SecRingIso_FnCorresp_unique
import Theorems.hex_37.hex_6f.Thm_GlobalTheory_SegreCoord_Loc_unique
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_a8.hex_7c.Thm_GlobalTheory_SmoothLocusAdd_IsSumAt_unique
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_fb.hex_e2.Thm_GlobalTheory_Specialise_Specializes_pow
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_Specialise_Specializes_unique
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_SymFrame_HasGen_unique
import Theorems.hex_c3.hex_af.Thm_GlobalTheory_TUniq_Compat_unique
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_bf.hex_65.Thm_GlobalTheory_TanMod_TanSp_pt_add
import Theorems.hex_83.hex_95.Thm_GlobalTheory_TateTower_LevelIso_pow
import Theorems.hex_be.hex_f9.Thm_GlobalTheory_TauTwist_IsScalarForm_pow
import Theorems.hex_bb.hex_98.Thm_GlobalTheory_ThetaAffineGlue_unique
import Theorems.hex_8f.hex_d6.Thm_GlobalTheory_ThetaBundleSym_HasFactor_pow
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_d9.hex_f5.Thm_GlobalTheory_ThetaCompare_Reg_pow
import Theorems.hex_30.hex_ba.Thm_GlobalTheory_ThetaFn_HasAnConst_unique
import Theorems.hex_54.hex_65.Thm_GlobalTheory_ThetaFn_IsPullConst_unique
import Theorems.hex_ac.hex_df.Thm_GlobalTheory_ThetaReal_UnivBasis_unique
import Theorems.hex_f9.hex_91.Thm_GlobalTheory_ThetaTranslate_ActVal_unique
import Theorems.hex_9a.hex_69.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_unique
import Theorems.hex_2d.hex_5a.Thm_GlobalTheory_ThetaUnit_IsPullTerm_unique
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_97.hex_ba.Thm_GlobalTheory_TorsionLift_Im_pow
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_TorusCube_HasVal_inv
import Theorems.hex_9e.hex_c5.Thm_GlobalTheory_TorusUnit_IsCharNear_unique
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_a6.hex_7e.Thm_GlobalTheory_UT_CoefField_HE_pow
import Theorems.hex_a2.hex_5e.Thm_GlobalTheory_UT_CoefVal_HV_pow
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_29.hex_86.Thm_GlobalTheory_UT_PhiOrder_Rep_pow
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_02.hex_ef.Thm_GlobalTheory_UT_SymFrame_GRep_pow
import Theorems.hex_58.hex_98.Thm_GlobalTheory_UT_ThetaConstVal_pow_eq_one_of_nsmul
import Theorems.hex_65.hex_c4.Thm_GlobalTheory_UT_expBijF_and_expandsF_lin
import Theorems.hex_8c.hex_65.Thm_GlobalTheory_UU_CubWeil_mul_left
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_f4.hex_07.Thm_GlobalTheory_UU_RedOnto_Coords_unique
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_7f.hex_54.Thm_GlobalTheory_UU_TorusCompat_unique
import Theorems.hex_18.hex_da.Thm_GlobalTheory_UnitTheta_isUnit_level
import Theorems.hex_5a.hex_72.Thm_GlobalTheory_VB_IsMaxSubDeg_unique
import Theorems.hex_77.hex_f0.Thm_GlobalTheory_VolPoly_IsSec_pow
import Theorems.hex_f5.hex_84.Thm_GlobalTheory_WeierstrassCurve_IsAddLawHom_unique
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_f0.hex_7e.Thm_GlobalTheory_ZH_FrameNorm_Reg_pow
import Theorems.hex_96.hex_0e.Thm_GlobalTheory_ZH_PowSec_GV_unique
import Theorems.hex_a8.hex_e3.Thm_GlobalTheory_ZH_PowSec_Ratio_unique
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_79.hex_93.Thm_GlobalTheory_ZH_PowSec_Reg_pow
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_c3.hex_1c.Thm_GlobalTheory_ZH_SecValue_ValM_unique
import Theorems.hex_98.hex_7e.Thm_GlobalTheory_ZH_TestVal_isUnit_level
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_a1.hex_c0.Thm_GlobalTheory_ZH_TorusVal_NormIs_unique
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_13.hex_20.Thm_GlobalTheory_ZH_WeightBound_isUnit_level
import Theorems.hex_45.hex_d0.Thm_GlobalTheory_ZJ_GenericTorus_Rel_unique
import Theorems.hex_1d.hex_6a.Thm_GlobalTheory_ZJ_TestNorm_IsLift_unique
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_ZM_Coord_unique
import Theorems.hex_ac.hex_f3.Thm_GlobalTheory_ZM_UnivProp_TBy_unique
import Theorems.hex_8f.hex_de.Thm_GlobalTheory_ZV_MapDeg_unique
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_c0.hex_1e.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_complete
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_f1.hex_03.Thm_ReciprocityTheory_L2DbarEstimates_Y_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.UPoinc.USum GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.ExactWeight
open GlobalTheory.ZH.WeightBound GlobalTheory.ZH.GlobalGen GlobalTheory.TorusExt
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {p : ℕ} [Fact p.Prime]
  {y₀ : S.R →+* PadicAlgCl p} {u : ρ.UTest p y₀}
attribute [local instance] gtGroup
set_option maxHeartbeats 1000000
namespace GlobalTheory.UPoinc.ExactWeight
theorem _root_.solution : ∀ {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {p : ℕ}
    [Fact p.Prime] {y₀ : S.R →+* PadicAlgCl p} (u : ρ.UTest p y₀) (l : u.Lab),
    LL → TwistBCSpanStatement → TWM.VRatioGtStatement → TWStatement → UUStatement → UTorsSt →
    ∀ [CharZero u.V] {ϖ : u.V} (hϖ : Irreducible ϖ) {Q : u.D.toPre.X → ℤ}, QForm.IsQ u.D.toPre ϖ Q →
    ∀ {v : AddValuation (PadicAlgCl p) (WithTop ℚ)} (hv : ValOver ϖ (PadicAlgCl p) v)
      (Φ : u.Geom) {w₀ : W0 u.U.toUnifPre}, NormW u.U.toUnifPre w₀ Φ.rig →
    ∀ {th₀ : SecA u.A (PadicAlgCl p) 1} {ϑ : Fam u.D.toPre (PadicAlgCl p) 1},
      u.U.ExpandsF (PadicAlgCl p) 1 w₀ th₀ ϑ → Prim u.D Q v ϑ →
    ∀ {c : PadicAlgCl p}, c ≠ 0 → (∀ j, Φ.th.f j =
      liftFun u.A.A _ ((Scheme.ΓSpecIso (CommRingCat.of (PadicAlgCl p))).inv.hom c) * th₀.f j) →
    (∀ a : o, ‖y₀ (algebraMap o S.R a)‖ ≤ 1) →
    ∀ (m k : ℕ), S.N = m ^ 2 → 2 ≤ k → k ∣ m → ∀ ν : u.D.toPre.X,
    ∃ h ∈ l.yy.ker, k • m • h = 0 ∧ ∃ ph : QkPt u.D.toPre (PadicAlgCl p) (S.r * S.N), ph.y = 0 ∧
      QkToAkU u.U.toUnifPre (PadicAlgCl p) (S.r * S.N) ph (Φ.pt h) ∧ (∀ (w : GlobalTheory.UT.Frm u.D.toPre (PadicAlgCl p) S.N ph.g.b), w.IsGen → GenV hϖ hv w 0 →
      ∀ (t : SecA u.A (PadicAlgCl p) S.N) (σ : Fam u.D.toPre (PadicAlgCl p) S.N),
        IsComb Φ.s (fun j => y₀ (algebraMap o S.R (S.proj _ (l.wt (m • ν)) j ρ.i₀))) t →
        u.U.ExpandsF (PadicAlgCl p) S.N w₀ t σ → v (coef σ ph.g w (m • ν)) = v c + ((Q ν : ℚ) : WithTop ℚ)) := by
  intro o Ω _ _ _ _ S ρ p _ y₀ u l hLL hT hVR hTW hUU hU _ ϖ hϖ Q hQ v hv Φ w₀ hw₀ th₀ ϑ hexp hprim c _ hc hint m k hNm hk
    hkm ν
  obtain rfl : m = ρ.n ^ ρ.k := Nat.pow_left_injective two_ne_zero (hNm.symm.trans ρ.N_eq)
  have hA : AdmBase u.V (maximalIdeal u.V) := ⟨inferInstance, inferInstance, inferInstance, u.complete⟩
  have hd : k * ρ.n ^ ρ.k ∣ S.r * S.N := Dvd.dvd.mul_left (by rw [hNm, pow_two]; exact Nat.mul_dvd_mul_right hkm _) _
  have hku : IsUnit (k : u.V) :=
    isUnit_of_dvd_unit (Nat.cast_dvd_cast ((dvd_mul_right k _).trans hd)) (isUnit_level u hint)
  obtain ⟨g, hg, hgv⟩ := pull_term hLL hT hVR hTW hUU u.complete hϖ hQ hv u.semi u.U hw₀ hexp hprim hc hNm ρ.n_odd.pow
    Φ.α_gen Φ.α_norm Φ.s_zero hk hkm hku ν
  have hB := u.D.tau_bimult
  have k1 : 1 ≤ S.r * S.N := Nat.mul_pos S.r_pos (N_pos S)
  have z : (S.r * S.N) • g = iota hB (PadicAlgCl p) 0 := by
    obtain ⟨d, hd⟩ := hd
    rw [map_zero, hd, _root_.mul_comm _ d, mul_smul, hg, smul_zero]
  obtain ⟨f, hf⟩ := hU u.V u.complete u.A u.G u.D u.U (PadicAlgCl p) (S.r * S.N) k1
  have hx₀ := (hf.1 (qkMk hB 0 g z) _).2 rfl
  obtain ⟨a, ha, -⟩ := Φ.pt_bij _ (hx₀ w₀ hw₀.1).1
  have ht := ThetaConstVal.pow_eq_one_of_nsmul hB f hf.2.2.2.1 (qkMk hB 0 g z) rfl _ hg
  rw [← ha] at hx₀ ht
  have h0 : Φ.pt 0 = 1 := by
    have := Φ.pt_add 0 0
    rw [add_zero] at this
    exact (mul_eq_left.1 this.symm)
  have hn : ∀ (n : ℕ) b, Φ.pt (n • b) = Φ.pt b ^ n := fun n b => by
    induction n with
    | zero => rw [zero_smul, h0, pow_zero]
    | succ n ih => rw [succ_nsmul, Φ.pt_add, ih, pow_succ]
  refine ⟨a, l.yy_eq a _ _ hx₀ (Φ.pt_over a), ?_, qkMk hB 0 g z, rfl, hx₀, fun w hw hw0 t σ hct hσ => ?_⟩
  · rw [smul_smul]
    exact (Φ.pt_bij 1 (one_pow _)).unique ((hn _ a).trans ht) h0
  · obtain ⟨σ₁, hσ₁, -⟩ := ((expBijF_and_expandsF_lin hLL u.V _ hA u.D u.A u.G u.semi u.U).1 (PadicAlgCl p) S.N (N_pos S) w₀
      hw₀.1).1 (Φ.s ρ.i₀)
    rw [coef_proj hLL hU l Φ hw₀.1 _ _ hct hσ hσ₁ hw]
    exact hgv w hw hw0 σ₁ hσ₁
end GlobalTheory.UPoinc.ExactWeight
