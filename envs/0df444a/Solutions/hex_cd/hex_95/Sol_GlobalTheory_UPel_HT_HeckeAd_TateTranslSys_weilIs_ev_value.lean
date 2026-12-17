-- Prove2me | solution 1 for GlobalTheory.UPel.HT.HeckeAd.TateTranslSys.weilIs_ev_value
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:18:15.442523+00:00
-- url     : https://prove2.me/submissions/90589e2a-c95e-4f8f-aec4-25c01a910ea8

import Mathlib
import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
import Definitions.hex_56.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompEqOneOfTransl
import Definitions.hex_14.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeSubAFiniteFree
import Definitions.hex_a8.hex_c9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ConstGen
import Definitions.hex_b7.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelPosOfCoprime
import Definitions.hex_08.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenMovePow
import Definitions.hex_28.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BiadditiveOfTrivAxes
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_62.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilIsDiagRoot
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_0c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ProdSurjectiveGeometricPoints
import Definitions.hex_d9.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_MixCore
import Definitions.hex_ae.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilCommutatorPairingTorsionGeometricPoint
import Definitions.hex_41.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutatorPairingHeckeTranslateEqZeta
import Definitions.hex_31.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTateSimilitudeHeckeTranslateGeometric
import Definitions.hex_12.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTateSimilitudeHeckeTranslateLatticeSystem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_10.hex_45.Thm_GlobalTheory_AbDual_IsCorrForm_pull
import Theorems.hex_43.hex_16.Thm_GlobalTheory_AbLaw_MulN_isMonHom_mulA
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_ab.hex_8c.Thm_GlobalTheory_CommutatorPairing_weilIs_unique
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_50.hex_47.Thm_GlobalTheory_Degen_FormalEmb_tower
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_c8.hex_15.Thm_GlobalTheory_Ex_AllLevels_ev_nsmul
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_2b.hex_1b.Thm_GlobalTheory_FrameMove_comp_pow
import Theorems.hex_64.hex_85.Thm_GlobalTheory_HeckeTate_ev_nsmul
import Theorems.hex_28.hex_aa.Thm_GlobalTheory_HeckeWeilValue_lbIso_mulA_diag
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_12.hex_46.Thm_GlobalTheory_RingIface_tower
import Theorems.hex_77.hex_02.Thm_GlobalTheory_SS_AmpCub_ample
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_87.hex_7c.Thm_GlobalTheory_UPel_HT_Hecke_TateTransl_ev_nsmul
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_91.hex_fc.Thm_GlobalTheory_Unif_PolyStep_tower
import Theorems.hex_91.hex_03.Thm_GlobalTheory_VeryAmplePow_ample
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_84.hex_20.Thm_GlobalTheory_WeilIsogeny_weilIs_pull_hom
import Theorems.hex_30.hex_34.Thm_GlobalTheory_ZH_AbelianPart_ab
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_ec.hex_9f.Thm_GlobalTheory_globalFns_holds
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_82.hex_0b.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_tower
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_4c.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_pull
import Theorems.hex_06.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isMonHom_mulA
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_96.hex_94.Thm_ScalarTowerAlt_Bridge_tower


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke
open GlobalTheory.UPel.HT.HeckeAd GlobalTheory.UPel.HT.Hecke.TateTransl
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.HeckeAd GlobalTheory.UPel.HT.HeckeAd.TateTranslSys
namespace GlobalTheory.UPel.HT.HeckeAd.TateTranslSys
theorem _root_.solution {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R} {M : ℕ}
    {S : Scheme.{0}} {s : S ⟶ Sp R} (o : Obj b M s) {κ : Type} [Field κ] [IsAlgClosed κ] {x : Sp κ ⟶ S}
    (I : TateIsoO D κ (Over.mk x ⟶ o.A) (fun c g => g ≫ o.act.act c)
      (fun n g g' z => Out.WeilIs o.A (o.P.pull (lift (𝟙 o.A) (𝟙 o.A)).left) n g g' (unitOn z)))
    (k m n : ℕ) (hk : 0 < k) (hm : 0 < m) (hn : 0 < n) (hp : (n * (m * k ^ 2)).Coprime p) (w w' : D.La)
    (e : (Γ((Over.mk x).left, ⊤))ˣ)
    (he : Out.WeilIs o.A (o.P.pull (lift (𝟙 o.A) (𝟙 o.A)).left) ((n * m : ℕ) : ℤ) (I.ev (n * k) w)
      (I.ev (n * k) w') e) :
    e = unitOn (I.ζ (n * (m * k ^ 2)) ^ (2 * D.EF (m • w) (m • w'))) := by
  have hG : Out.GlobalFnsSt := GlobalTheory.globalFns_holds
  have hL : (o.P.pull (lift (𝟙 o.A) (𝟙 o.A)).left).IsLB := pull_isLB o.isLB _
  have hN : 0 < n * (m * k ^ 2) := by positivity
  have eN : n * (m * k ^ 2) = n * k * (m * k) := by ring
  have hev : ∀ w : D.La, I.ev (n * k) w = I.ev (n * (m * k ^ 2)) (m • w) ≫ Out.mulA o.A k := fun w => by
    rw [Out.mulA, MonObj.comp_pow, Category.comp_id, ← TateIsoO.ev_nsmul, smul_smul, mul_comm k m,
      TateIsoO.ev_nsmul, eN, I.tower (n * k) (m * k) (by positivity) (by positivity) (by rw [← eN]; exact hp)]
  haveI := isMonHom_mulA (A := o.A) k
  have hw := GlobalTheory.HeckeWeilValue.lbIso_mulA_diag o.ab o.isLB o.ample o.rig₁ o.rig₂ k
  rw [hev w, hev w'] at he
  have h1 := GlobalTheory.WeilIsogeny.weilIs_pull_hom hG o.ab hL hL (Out.mulA o.A k) hw he
  have h2 := I.isom (n * (m * k ^ 2)) hN hp (m • w) (m • w')
  have eZ : ((n * m : ℕ) : ℤ) * ((k ^ 2 : ℕ) : ℤ) = ((n * (m * k ^ 2) : ℕ) : ℤ) := by push_cast; ring
  rw [eZ] at h1
  exact GlobalTheory.CommutatorPairing.weilIs_unique hG o.ab hL h1 h2
end GlobalTheory.UPel.HT.HeckeAd.TateTranslSys
