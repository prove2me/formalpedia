-- Prove2me | solution 1 for GlobalTheory.GoodPol.relAmple_of_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:03:24.877482+00:00
-- url     : https://prove2.me/submissions/01818e3c-72da-494b-b1ea-31421dd98d06

import Mathlib
import Definitions.hex_a1.hex_26.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOneOfTriv
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_c6.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSectionsGenerateSquareBundle
import Definitions.hex_f3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAffineOpenNonzeroLocusOfFibrewiseAmpleStatement
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingStalkGeneric
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfIsDiscreteValuationRing
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianVarietyTorsionCardEqPowProof
import Definitions.hex_12.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_InKIffTrivialTwist
import Definitions.hex_e1.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSecPullNeZero
import Definitions.hex_99.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsClosedSubschemeTranslationKernel
import Definitions.hex_b4.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOfQuasiAffine
import Definitions.hex_87.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FlatKernelPolarisationCosetsOverDVRStatement
import Definitions.hex_9f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSabExtension
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_66.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsOActExtendDedekind
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_5e.hex_b6.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ArcFamSt
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_dc.hex_10.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrincipallyPolarizedCMExtensionDvr
import Theorems.hex_fc.hex_53.Thm_GlobalTheory_GoodPol_eq_one_of_inK
import Theorems.hex_98.hex_d4.Thm_GlobalTheory_GoodPol_inK_of_triv
import Theorems.hex_dc.hex_c3.Thm_GlobalTheory_GoodPol_exists_ne_zero
import Theorems.hex_c9.hex_05.Thm_GlobalTheory_GoodPol_exists_generating
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_8e.hex_3f.Thm_GlobalTheory_AbLaw_isLB_pw
import Theorems.hex_12.hex_59.Thm_GlobalTheory_AbLaw_veryAmpleBy_pw_of_affine_loci
import Theorems.hex_fe.hex_69.Thm_GlobalTheory_AmpleCrit_pull_pw_eq
import Theorems.hex_3f.hex_9e.Thm_GlobalTheory_AmpleCrit_pw_pw_eq
import Theorems.hex_f5.hex_3e.Thm_GlobalTheory_AmpleCrit_relAmple_of_effective
import Theorems.hex_7b.hex_56.Thm_GlobalTheory_AmpleCrit_triv_translDiff_push
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_dc.hex_af.Thm_GlobalTheory_EffCartierData_pull_comp
import Theorems.hex_49.hex_75.Thm_GlobalTheory_GoodPol_eq_one_of_triv
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_56.hex_53.Thm_GlobalTheory_KernelYoneda_hom_ext
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_28.hex_4e.Thm_GlobalTheory_PolPull_isAbelianScheme_of_isGrpPullback
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_d2.hex_ad.Thm_GlobalTheory_T_isAffineOpen_nonzeroLocus_of_fibrewise_ample
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_3e.hex_93.Thm_GlobalTheory_Unif_relAmple_iff_veryAmpleBy
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_95.hex_55.Thm_GlobalTheory_abMulN_holds
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_ff.hex_b6.Thm_GlobalTheory_valuationRing_henselian_and_lift_of_isAlgClosed
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_b3.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_relAmple_pull
import Theorems.hex_90.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_cubePull
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models GlobalTheory.ZM
open GlobalTheory GlobalTheory.GoodPol
variable {V K : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K] [Algebra V K] [IsFractionRing V K]
  {A : Over (Sp V)} [GrpObj A] [IsCommMonObj A] {L : RigLB A} {A' : Over (Sp K)} [GrpObj A'] {φ : A'.left ⟶ A.left}
  {L' : LB A'.left}
namespace GlobalTheory.GoodPol
theorem _root_.solution (hl : Out.Laws) (hA : IsAbelianScheme A) (c : CubicalStr A L)
    (h : IsGrpPullback A' A (spMap (algebraMap V K)) φ) (hL' : L'.IsLB) (hw : LBIso L' (L.L.pull φ))
    (ha : Out.RelAmple A' L') (hk : Out.KTriv A' L') : Out.RelAmple A L.L := by
  have hL := L.isLB
  have := hA.proper
  let F := AlgebraicClosure K
  obtain ⟨O, hO, hloc⟩ := IsLocalRing.exists_factor_valuationRing ((algebraMap K F).comp (algebraMap V K))
  let g : V →+* O := ((algebraMap K F).comp (algebraMap V K)).codRestrict O.toSubring hO
  have : IsLocalHom g := hloc
  have hg : Function.Injective g := fun a b e =>
    IsFractionRing.injective V K ((algebraMap K F).injective (congrArg Subtype.val e))
  have ha₀ : Out.RelAmple (Over.mk (pullback.snd A.hom (spMap (algebraMap V K))))
      (L.L.pull (pullback.fst A.hom (spMap (algebraMap V K)))) := by
    have e : LBIso (L.L.pull (pullback.fst A.hom (spMap (algebraMap V K)))) (L'.pull h.1.isoPullback.inv) := by
      refine (CechPic.cls_eq_iff (pull_isLB hL _) (pull_isLB hL' _)).1 ?_
      rw [CechPic.cls_pull hL, CechPic.cls_pull hL', (CechPic.cls_eq_iff hL' (pull_isLB hL _)).2 hw,
        CechPic.cls_pull hL, ← CechPic.pull_comp, IsPullback.isoPullback_inv_fst]
    obtain ⟨w, hw'⟩ := e
    exact relAmple_pull (f := 𝟙 _) (A' := Over.mk (pullback.snd A.hom (spMap (algebraMap V K))))
      (IsPullback.of_horiz_isIso ⟨h.1.isoPullback_inv_snd.trans (Category.comp_id _).symm⟩) hL' (pull_isLB hL _)
      ((isGen_iff w).1 hw') ⊤ (isAffineOpen_top _) (fun _ => trivial) ha
  obtain ⟨d, m, u, hd, hu⟩ := exists_generating hA c O F g hg ha₀
  let k := IsLocalRing.ResidueField O
  have : IsAlgClosed k := (valuationRing_henselian_and_lift_of_isAlgClosed O F).2.1
  let β : V →+* k := (IsLocalRing.residue O).comp g
  have hs : Out.RelAmple (Over.mk (pullback.snd A.hom (spMap β))) (L.L.pull (pullback.fst A.hom (spMap β))) := by
    let B : Over (Sp k) := (Over.pullback (spMap β)).obj A
    let π : B.left ⟶ A.left := pullback.fst A.hom (spMap β)
    have hB : IsGrpPullback B A (spMap β) π := isGrpPullback_pullback A _
    have hBA := PolPull.isAbelianScheme_of_isGrpPullback hA hB
    have := hBA.comm
    obtain ⟨hLB, hr, ⟨c', -⟩, -⟩ := Out.CubePf.cubePull _ _ A B (cubeMapOf hB) L c
    have hσ := exists_ne_zero π (eSec B (IsLocalRing.closedPoint k)) (isLB_pw hL d) u hu
    rw [AmpleCrit.pull_pw_eq] at hσ
    obtain ⟨σ, hσ⟩ := hσ
    obtain ⟨n, hn, hp⟩ := Nat.exists_infinite_primes (2 * d + ringChar k + 1)
    have hnk : (n : k) ≠ 0 := fun e => by
      rcases hp.eq_one_or_self_of_dvd _ ((ringChar.spec k n).1 e) with e' | e'
      · exact CharP.ringChar_ne_one e'
      · omega
    have hnV : IsUnit (n : V) := IsUnit.of_map β _ (by rw [map_natCast]; exact hnk.isUnit)
    have hnS : IsUnit (n : Γ(Sp V, ⊤)) := by
      simpa using hnV.map (Scheme.ΓSpecIso (CommRingCat.of V)).commRingCatIsoToRingEquiv.symm
    refine AmpleCrit.relAmple_of_effective abMulN_holds k (Field.toIsField k) B hBA ((cubeMapOf hB).rigLB L hLB hr) c'
      d σ hd hσ k (𝟙 _) n hp hnk (fun e => by have := Nat.le_of_dvd (by omega) e; omega) fun x hx ht => ?_
    have e : pushHom hB _ x = 1 := eq_one_of_triv hl hA c O F (spMap g)
      ((Category.id_comp _).trans (Spec.map_comp (CommRingCat.ofHom g) (CommRingCat.ofHom (IsLocalRing.residue O))))
      hnS (fun y hy => eq_one_of_inK h hL hL' hw hk (spMap (algebraMap K F))
        ((Spec.map_comp (CommRingCat.ofHom g) (CommRingCat.ofHom (algebraMap O F))).symm.trans
          (Spec.map_comp (CommRingCat.ofHom (algebraMap V K)) (CommRingCat.ofHom (algebraMap K F)))) y (inK_of_triv hy))
      (pushHom hB _ x) (by rw [← map_pow, hx, map_one]) (AmpleCrit.triv_translDiff_push hB hL x ht)
    have e' := e.trans (map_one (pushHom hB (Over.mk (𝟙 _)))).symm
    exact Over.OverMorphism.ext (hB.1.hom_ext (congrArg (fun q => q.left) e') (by rw [Over.w, Over.w]))
  have aff := GlobalTheory.T.isAffineOpen_nonzeroLocus_of_fibrewise_ample V _ A.hom L.L d m u hd hA.proper hL hu (fun q hq => by
    by_cases h0 : q = ⊥
    · exact ⟨K, inferInstance, algebraMap V K,
        h0 ▸ (RingHom.injective_iff_ker_eq_bot _).1 (IsFractionRing.injective V K), ha₀⟩
    · refine ⟨k, inferInstance, β, ?_, hs⟩
      rw [IsLocalRing.eq_maximalIdeal (hq.isMaximal h0)]
      ext a
      rw [RingHom.mem_ker, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← isUnit_map_iff β, isUnit_iff_ne_zero,
        not_not])
  obtain ⟨e, he, hv⟩ := veryAmpleBy_pw_of_affine_loci V _ A.hom _ m u (isLB_pw hL _) hu aff
  rw [AmpleCrit.pw_pw_eq, ← Nat.cast_mul] at hv
  exact (Unif.relAmple_iff_veryAmpleBy V A L.L hL).2 ⟨d * e, Nat.mul_pos (by omega) he, hv⟩
end GlobalTheory.GoodPol
