-- Prove2me | solution 1 for GlobalTheory.CM.FamCompare.exists_period
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:40:16.469814+00:00
-- url     : https://prove2.me/submissions/6f1543b7-6526-4d83-906f-8fa6a7a1173d

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_31.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_EllipticFibrePrincipalData
import Definitions.hex_4a.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKroneckerCharIff
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsEtaMeanOfIsKroneckerChar
import Definitions.hex_3a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsConjAction
import Definitions.hex_9a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniformisationOfPoint
import Definitions.hex_24.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_T2SpacePtsOverOfIsSeparated
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsDerivAt0NotIsDerivAlong
import Definitions.hex_78.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PrincipalRootReZeroImSq
import Theorems.hex_9b.hex_a8.Thm_GlobalTheory_CM_FamCompare_nonneg_span
import Theorems.hex_58.hex_3d.Thm_GlobalTheory_CM_FamCompare_exists_complexStructure
import Theorems.hex_3e.hex_30.Thm_GlobalTheory_CM_FamCompare_baseChange_skew
import Theorems.hex_d1.hex_b7.Thm_GlobalTheory_CM_FamCompare_baseChange_alt
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_57.hex_89.Thm_GlobalTheory_IsSymplecticBasis_baseChange
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_e0.hex_da.Thm_GlobalTheory_LiftsToDetOne_mul
import Theorems.hex_b0.hex_d8.Thm_GlobalTheory_LiftsToSymplectic_mul
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_88.hex_10.Thm_GlobalTheory_PeriodCompare_finiteDimensional
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_PeriodCompare_isPeriod_of_presents
import Theorems.hex_b7.hex_6d.Thm_GlobalTheory_PeriodCompare_mem_domain
import Theorems.hex_c2.hex_f8.Thm_GlobalTheory_PeriodNonempty_exists_diag_real
import Theorems.hex_78.hex_81.Thm_GlobalTheory_PeriodNonempty_sum_type
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_0d.hex_04.Thm_GlobalTheory_PrincipalDatum_exists_complexStructure
import Theorems.hex_bb.hex_76.Thm_GlobalTheory_PrincipalDatum_principal_root_re_zero_im_sq
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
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
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inl
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inr
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_im
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_re
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
attribute [local simp] GlobalTheory.torusCoord_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.FamCompare
open GlobalTheory.IndefiniteRowSideFullHecke
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
open scoped TensorProduct
open PeriodMapPresentation
namespace GlobalTheory.CM.FamCompare
theorem _root_.solution (D : Datum H) (N₁ N₂ : Submodule (𝓞 E) D.La) (hs : ∀ z, ∃ n : ℕ, 0 < n ∧ n • z ∈ N₁ ⊔ N₂)
    (ho : ∀ x ∈ N₁, ∀ y ∈ N₂, D.EF x y = 0) (p₁ : ∀ x ∈ N₁, 0 ≤ H.rt0.im * D.EF (H.w0 • x) x)
    (p₂ : ∀ x ∈ N₂, H.rt0.im * D.EF (H.w0 • x) x ≤ 0) {g : ℕ} {ty : Fin g → (E →+* ℂ)}
    (hty : Geo.Tor.IsTypeFn H D.p D.q ty) :
    ∃ (Pe : D.La →+ (Fin g → ℂ)) (hP : IsPeriod D ty Pe),
      N₁ ≤ PureType.lat hP H.rt0 ∧ N₂ ≤ PureType.lat hP (-H.rt0) := by
  obtain ⟨_, _⟩ := PeriodCompare.finiteDimensional D
  obtain ⟨hre, him⟩ := principal_root_re_zero_im_sq H
  have hsq : H.rt0.im ^ 2 = H.d := by
    have := congrArg Complex.re H.sqrt_neg_disc_sq
    simp [pow_two, hre] at this
    rw [sq, this]
  let W : Submodule (𝓞 E) D.La → Submodule ℝ (ℝ ⊗[ℤ] D.La) := fun N =>
    Submodule.span ℝ ((fun m => (1 : ℝ) ⊗ₜ[ℤ] m) '' (N.restrictScalars ℤ : Submodule ℤ D.La))
  have hW : ∀ N m, m ∈ N → (1 : ℝ) ⊗ₜ[ℤ] m ∈ W N := fun N m hm => Submodule.subset_span ⟨m, hm, rfl⟩
  have act : ∀ (a : 𝓞 E) (r : ℝ) (m : D.La), actR D a (r ⊗ₜ m) = r ⊗ₜ (a • m) := fun _ _ _ => rfl
  have st : ∀ N (a : 𝓞 E), ∀ x ∈ W N, actR D a x ∈ W N := fun N a =>
    show W N ≤ (W N).comap (actR D a) from Submodule.span_le.2 (by
      rintro _ ⟨m, hm, rfl⟩
      exact hW N _ (N.smul_mem a hm))
  have mul : ∀ (a b : 𝓞 E) x, actR D a (actR D b x) = actR D (a * b) x := fun a b x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' k k' => simp only [map_add, k, k']
    | tmul r m => rw [act, act, act, mul_smul]
  have two : ∀ m, D.EF (H.rt • m) m = 2 * D.EF (H.w0 • m) m := fun m => by
    have : D.EF ((2 * H.w0) • m) m = D.EF ((1 + H.rt) • m) m := by rw [H.two_weight_eq_one_add_root]
    rw [two_mul, add_smul, add_smul, one_smul, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, D.alt] at this
    linarith
  have nn : ∀ (N : Submodule (𝓞 E) D.La) (t : ℝ), (∀ m ∈ N, 0 ≤ t * D.EF (H.w0 • m) m) →
      ∀ x ∈ W N, 0 ≤ t * D.EF.baseChange ℝ (actR D H.rt x) x := fun N t h x hx => by
    have := nonneg_span (D.EF.compLeft (DistribMulAction.toLinearMap ℤ D.La H.rt)) (N.restrictScalars ℤ) t
      (fun m hm => by
        show 0 ≤ t * (D.EF (H.rt • m) m : ℝ)
        rw [two]
        push_cast
        linarith [h m hm]) hx
    refine this.trans_eq (congrArg _ ?_)
    have k : (D.EF.compLeft (DistribMulAction.toLinearMap ℤ D.La H.rt)).baseChange ℝ =
        (D.EF.baseChange ℝ).compLeft (actR D H.rt) := by
      ext a b
      simp [act]
      rfl
    rw [k]
    rfl
  have htop : W N₁ ⊔ W N₂ = ⊤ :=
    (top_le_iff.1 fun x _ => by
      induction x using TensorProduct.induction_on with
      | zero => exact zero_mem _
      | add x x' k k' => exact add_mem (k trivial) (k' trivial)
      | tmul r m =>
        obtain ⟨n, hn, h⟩ := hs m
        obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 h
        have : r ⊗ₜ[ℤ] m = (r / n) • ((1 : ℝ) ⊗ₜ[ℤ] a + (1 : ℝ) ⊗ₜ[ℤ] b) := by
          rw [← TensorProduct.tmul_add, e, TensorProduct.tmul_smul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
            div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne'), TensorProduct.smul_tmul', smul_eq_mul, _root_.mul_one]
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.add_mem_sup (hW _ a ha) (hW _ b hb)))
  obtain ⟨J₀, -, -, hJ₀, -⟩ := D.dom
  obtain ⟨J, j₁, j₂, hJ, hinv, hpos⟩ := exists_complexStructure (D.EF.baseChange ℝ) (baseChange_alt D)
    (fun x hx => by_contra fun h => (hJ₀ x h).ne' (by rw [baseChange_alt, hx, neg_zero])) (actR D H.rt) him
    (fun x => by
      rw [mul, ← sq, H.rt_sq, hsq]
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x x' k k' => simp only [map_add, k, k', smul_add]
      | tmul r m =>
        rw [act, neg_smul, Nat.cast_smul_eq_nsmul, TensorProduct.tmul_neg, neg_smul, Nat.cast_smul_eq_nsmul,
          TensorProduct.tmul_smul])
    (baseChange_skew _ _ _ fun x y => by
      show D.EF (H.rt • x) y = -D.EF x (H.rt • y)
      rw [D.adj, bar_rt, neg_smul, map_neg])
    htop
    (fun x hx y hy => by
      refine Submodule.span_induction₂ (p := fun x y _ _ => D.EF.baseChange ℝ x y = 0) ?_ (by simp) (by simp)
        (fun _ _ _ _ _ _ k k' => by simp [k, k']) (fun _ _ _ _ _ _ k k' => by simp [k, k'])
        (fun _ _ _ _ _ k => by simp [k]) (fun _ _ _ _ _ k => by simp [k]) hx hy
      rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      simp [ho a ha b hb])
    (st N₁ _) (st N₂ _) (nn N₁ _ p₁) (nn N₂ _ fun m hm => by linarith [p₂ m hm])
  have hcomm : ∀ a, J ∘ₗ actR D a = actR D a ∘ₗ J := fun a => LinearMap.ext fun x => by
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 (htop ▸ Submodule.mem_top : x ∈ W N₁ ⊔ W N₂)
    simp only [LinearMap.comp_apply, map_add, j₁ u hu, j₂ v hv, j₁ _ (st N₁ a u hu), j₂ _ (st N₂ a v hv), map_smul, mul,
      mul_comm]
  have hdom := PeriodCompare.mem_domain D hJ hcomm hinv hpos
  let ρ : 𝓞 E →+* Module.End ℝ (ℝ ⊗[ℤ] D.La) :=
    (Module.End.baseChangeHom ℤ ℝ D.La : Module.End ℤ D.La →+* Module.End ℝ (ℝ ⊗[ℤ] D.La)).comp
      (Algebra.lsmul ℤ ℤ D.La : 𝓞 E →ₐ[ℤ] Module.End ℤ D.La)
  obtain ⟨e, heJ, heρ⟩ := PeriodNonempty.exists_diag_real J hJ ρ ty fun a => by
    have k := (hdom.2.2.2.2 a).trans (PeriodNonempty.sum_type H hty (a : E)).symm
    have k₁ := congrArg Complex.re k
    have k₂ := congrArg Complex.im k
    simp only [Complex.sub_re, Complex.sub_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_mul_re, Complex.I_mul_im] at k₁ k₂
    exact ⟨hcomm a, show LinearMap.trace ℝ _ (actR D a) = _ by linarith,
      show LinearMap.trace ℝ _ (J ∘ₗ actR D a) = _ by linarith⟩
  let Pe : D.La →+ (Fin g → ℂ) := AddMonoidHom.mk' (fun x => e (1 ⊗ₜ x)) fun x y => by
    rw [TensorProduct.tmul_add, map_add]
  have hP : IsPeriod D ty Pe :=
    PeriodCompare.isPeriod_of_presents hdom ⟨e, fun _ => rfl, heJ, fun a v => funext (heρ a v)⟩
  have pure : ∀ (t : ℝ) (r : ℂ), t ≠ 0 → r = t * Complex.I → ∀ m, J (1 ⊗ₜ m) = t⁻¹ • actR D H.rt (1 ⊗ₜ m) →
      m ∈ PureType.lat hP r := fun t r ht hr m hm j hj => by
    have k := congrFun (heJ (1 ⊗ₜ m)) j
    rw [hm, map_smul, Pi.smul_apply, Pi.smul_apply, show e (actR D H.rt (1 ⊗ₜ m)) j = _ from heρ H.rt _ j,
      Complex.real_smul, smul_eq_mul, Complex.ofReal_inv,
      inv_mul_eq_iff_eq_mul₀ (Complex.ofReal_ne_zero.2 ht), ← _root_.mul_assoc, ← hr] at k
    exact (mul_eq_zero.1 ((sub_mul _ _ _).trans (sub_eq_zero.2 k))).resolve_left (sub_ne_zero.2 hj)
  exact ⟨Pe, hP, fun m hm => pure _ _ him (Complex.ext (by simp [hre]) (by simp)) m (j₁ _ (hW _ m hm)),
    fun m hm => pure (-H.rt0.im) _ (neg_ne_zero.2 him) (Complex.ext (by simp [hre]) (by simp)) m
      (by rw [j₂ _ (hW _ m hm), inv_neg])⟩
end GlobalTheory.CM.FamCompare
