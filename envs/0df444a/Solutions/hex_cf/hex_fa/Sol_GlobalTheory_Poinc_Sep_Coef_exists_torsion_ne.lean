-- Prove2me | solution 1 for GlobalTheory.Poinc.Sep.Coef.exists_torsion_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T01:39:20.015128+00:00
-- url     : https://prove2.me/submissions/d028fcd0-f622-43c2-8550-2fed95e0bbcb

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_37.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GsAppTopOfSection
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDominantToUnitLeft
import Definitions.hex_da.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GmSpMapUnitOn
import Definitions.hex_ee.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaNonvanishTorsion
import Definitions.hex_af.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntegralSectionUnitAt
import Definitions.hex_b9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullbackDegPreStrictLineBundleIso
import Definitions.hex_d4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenOfIsoRel
import Definitions.hex_fd.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionNe
import Theorems.hex_b5.hex_0a.Thm_GlobalTheory_Poinc_Sep_Coef_value_ne
import Theorems.hex_91.hex_3a.Thm_GlobalTheory_Poinc_Sep_Coef_exists_sec_fibre
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_0b.hex_6c.Thm_GlobalTheory_AbelianProjective_exists_sec_fibre
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_5f.hex_c2.Thm_GlobalTheory_FieldBaseChange_sval_pullOver
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_2b.hex_1b.Thm_GlobalTheory_FrameMove_comp_pow
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_03.hex_81.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HostConjugateIdeal_Level_Dvd_trans
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_35.hex_94.Thm_GlobalTheory_IsRatioFamily_gs_eq
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f1.hex_63.Thm_GlobalTheory_Poinc_Sep_theta_nonvanish_torsion
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_cc.hex_76.Thm_GlobalTheory_SecGlue_Rel_gs_eq
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_b0.hex_a9.Thm_GlobalTheory_ShFam_Pad_HTBound_Rep_map_one
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_07.hex_f5.Thm_P2M_GlobalTheory_FieldBaseChange_sval_zero__c17798940263
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_79.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_ext_val
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Sep GlobalTheory.Poinc.Sep.Coef
open GlobalTheory.UT
variable {V₁ : Type} [CommRing V₁] [IsDomain V₁] (D : DegPre V₁)
set_option maxHeartbeats 400000
namespace GlobalTheory.Poinc.Sep.Coef
theorem _root_.solution {K : Type} [Field K] [IsAlgClosed K] (ev : V₁ →+* K)
    (θ : FieldBaseChange.SecOver D.P.A.hom (LB.LinComb D.P.L (D.famφB 0) (DegPre.famε 1)))
    (hθ : ∃ j, (ThetaOne.pullTo D ev θ).f j ≠ 0) (N : ℕ) (hN : 2 ≤ N) (hNK : (N : K) ≠ 0) :
    ∃ p : Over.mk (spMap ev) ⟶ D.P.A, p ^ N = 1 ∧ ∀ (z : Sp K) J, Good D.P.L z J →
      sval (Z := Sp K) θ p.left z J ≠ 0 := by
  let P' := GlobalTheory.StrictPull.polPull D.P (spMap ev)
  let g := pullback.fst D.P.A.hom (spMap ev)
  have hg := isGrpPullback_pullback D.P.A (spMap ev)
  obtain ⟨θ', key⟩ := exists_sec_fibre D ev θ
  obtain ⟨x, hx, τ, v, -, hv, hv0⟩ := theta_nonvanish_torsion K P' N hN hNK θ' (fun h0 => by
    obtain ⟨j, hj⟩ := hθ
    have h0' : ∀ i, θ'.f i = 0 := fun i => congrFun (congrArg Subtype.val h0) i
    refine hj (sec_ext_val D.P.isLB (s' := (0 : FieldBaseChange.SecOver
      (fst (Over.mk (Spec.map (CommRingCat.ofHom ev))) D.P.A).left _)) (fun y J hJ => ?_) j)
    rw [FieldBaseChange.sval_zero' hJ]
    refine (FieldBaseChange.sval_pullOver _ _ θ _ hJ).trans ?_
    let T : Over (Sp K) := Over.mk (fst (Over.mk (spMap ev)) D.P.A).left
    let pt : T ⟶ P'.A := Over.homMk (pullback.lift (snd (Over.mk (spMap ev)) D.P.A).left
      (fst (Over.mk (spMap ev)) D.P.A).left ((Over.w (snd (Over.mk (spMap ev)) D.P.A)).trans
        (Over.w (fst (Over.mk (spMap ev)) D.P.A)).symm)) (pullback.lift_snd _ _ _)
    let b : T ⟶ baseOver (Sp K) := Over.homMk T.hom (Category.comp_id _)
    obtain ⟨k1, k2⟩ := key _ (lift b pt).left (𝟙 _ ≫ (snd (Over.mk (spMap ev)) D.P.A).left) y J
      ((Category.assoc _ _ _).symm.trans ((congrArg (fun m => m.left ≫ g) (lift_snd b pt)).trans
        ((pullback.lift_fst _ _ _).trans (Category.id_comp _).symm))) hJ
    refine k2.symm.trans ?_
    refine (congrArg (gs _ y _) (h0' _)).trans ((gs_eq _ _ _ k1 _).trans ?_)
    erw [map_zero, map_zero])
  let r : Over.mk (spMap ev) ⟶ Over.mk ((baseOver (Sp K)).hom ≫ spMap ev) := Over.homMk (𝟙 _) rfl
  have hl : (r ≫ pushHom hg _ x).left = x.left ≫ g := Category.id_comp _
  refine ⟨r ≫ pushHom hg _ x, (MonObj.comp_pow _ _ _).symm.trans ((congrArg (r ≫ ·) ((map_pow (pushHom hg _) x N).symm.trans
      ((congrArg (pushHom hg _) hx).trans (map_one _)))).trans (MonObj.comp_one _)), fun z J hJ => ?_⟩
  rw [hl]
  obtain ⟨k1, k2⟩ := key (Sp K) (ptSecT P'.A x).left (x.left ≫ g) z J
    ((Category.assoc _ _ _).symm.trans (congrArg (fun m => m.left ≫ g) (lift_snd (𝟙 _) x))) hJ
  exact fun h0 => value_ne P' θ' x τ v hv hv0 z (fun _ _ => J (x.left ≫ g))
    (Set.mem_iInter.2 fun _ => mem_pull.2 (hJ (x.left ≫ g))) (k2.trans h0)
end GlobalTheory.Poinc.Sep.Coef
