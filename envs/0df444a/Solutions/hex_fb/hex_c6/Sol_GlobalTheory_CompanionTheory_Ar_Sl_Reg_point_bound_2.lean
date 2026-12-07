-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Sl.Reg.point_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:14:45.340719+00:00
-- url     : https://prove2.me/submissions/9cd2e767-073c-4c19-9c1a-42e13b5aaaf4

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_be.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionValueUniqueBaseChangeStatement
import Definitions.hex_11.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TopLeOfClosedPoint
import Definitions.hex_91.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeIdealExtensionLocalDomainStatement
import Definitions.hex_28.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GroupSchemeIntegralNoetherianStatement
import Definitions.hex_68.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineBundleSectionDivisibleStatement
import Definitions.hex_b8.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionPointValuationRingLiftStatement
import Definitions.hex_87.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgebraicPointOverNumberFieldStatement
import Definitions.hex_14.hex_09.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionPointLineBundleUnitStatement
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_JacobsonClosedPointsToolsInt
import Definitions.hex_55.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionDivisibleByDenominator
import Theorems.hex_0b.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Reg_isClosed_of_maximal
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_5f.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Reg_top_le_of_closedPoint
import Theorems.hex_5b.hex_36.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Reg_valR_isUnit_iff
import Theorems.hex_58.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Reg_valR_res
import Theorems.hex_8b.hex_00.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Reg_valR_sc
import Theorems.hex_b7.hex_d2.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Transl_FG_sum_inv
import Theorems.hex_3e.hex_1a.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Transl_FG_sum_mul
import Theorems.hex_01.hex_da.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Transl_FG_sum_one
import Theorems.hex_9c.hex_5b.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Transl_FG_sum_pow
import Theorems.hex_43.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Transl_FG_sum_pull
import Theorems.hex_62.hex_83.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Transl_FG_v_inv
import Theorems.hex_5b.hex_85.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Transl_FG_v_one
import Theorems.hex_ab.hex_88.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Transl_sum_rigFG
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_c6.hex_23.Thm_GlobalTheory_T_algebraic_point_over_number_field
import Theorems.hex_ae.hex_cc.Thm_GlobalTheory_T_torsion_point_line_bundle_unit
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_T_torsion_point_valuation_ring_lift
import Theorems.hex_9c.hex_de.Thm_GlobalTheory_T_torsion_value_unique_base_change
import Theorems.hex_7e.hex_d0.Thm_GlobalTheory_ThetaCompare_Reg_mul
import Theorems.hex_a8.hex_37.Thm_GlobalTheory_TwistZero_Triv_mul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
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
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_7e.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_mul
import Theorems.hex_dc.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_mul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_6b.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Th_Sym_mul
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.CompanionTheory.Ar.Sl.Transl.FG.sum_inv
attribute [local simp] GlobalTheory.CompanionTheory.Ar.Sl.Transl.FG.sum_mul
attribute [local simp] GlobalTheory.CompanionTheory.Ar.Sl.Transl.FG.sum_one
attribute [local simp] GlobalTheory.CompanionTheory.Ar.Sl.Transl.FG.sum_pow
attribute [local simp] GlobalTheory.CompanionTheory.Ar.Sl.Transl.FG.sum_pull
attribute [local simp] GlobalTheory.CompanionTheory.Ar.Sl.Transl.FG.v_inv
attribute [local simp] GlobalTheory.CompanionTheory.Ar.Sl.Transl.FG.v_one
attribute [local simp] GlobalTheory.CompanionTheory.Ar.Sl.Transl.sum_rigFG
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.GrSum.map_of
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
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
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
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.Reg
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.CompanionTheory.Ar.Sl.Reg
theorem _root_.solution (D : PPData H L) (n : ℕ) (s : Out.H0 D.t.PP.L n) (d : 𝓞 L) (hd : d ≠ 0)
    (Hy : ∀ (K : Type) [Field K] [NumberField K] (c : 𝓞 L →+* K) (y : Over.mk (spMap c) ⟶ D.t.G) (N : ℕ) (T : K),
      TorsVal D.t.PP s y N T → IsIntegral ℤ (T / c d ^ (N ^ 2)))
    (i : D.t.PP.L.ι) (W : D.t.G.left.Opens) (hW : IsAffineOpen W)
    (hWU : W ≤ (LB.LinComb D.t.PP.L (K := Fin 1) (fun _ => 𝟙 _) (fun _ => (n : ℤ))).U (fun _ => i))
    (m : Ideal Γ(D.t.G.left, W)) (hm : m.IsMaximal) :
    ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (ψ : Γ(D.t.G.left, W) →+* O),
      (∀ b, b ∉ m → IsUnit (ψ b)) ∧ (∀ b ∈ m, ¬ IsUnit (ψ b)) ∧ Function.Injective (ψ.comp (sc D.t.G.hom W)) ∧
        ∃ c, ψ ((D.t.G.left.presheaf.map (homOfLE hWU).op).hom (s.f fun _ => i)) = ψ (sc D.t.G.hom W d) * c := by
  have hS := D.t.semi
  have := hS.smooth
  have := hS.separated
  let w : D.t.G.left := hW.fromSpec (⟨m, hm.isPrime⟩ : PrimeSpectrum Γ(D.t.G.left, W))
  have hwc : IsClosed ({w} : Set D.t.G.left) := isClosed_of_maximal D.t.G hW m
  have hwW : w ∈ W := by
    have : w ∈ Set.range hW.fromSpec := ⟨_, rfl⟩
    rwa [hW.range_fromSpec] at this
  have hmem : ∀ b : Γ(D.t.G.left, W), w ∈ D.t.G.left.basicOpen b ↔ b ∉ m := fun b => by
    have h1 : w ∈ D.t.G.left.basicOpen b ↔ (⟨m, hm.isPrime⟩ : PrimeSpectrum Γ(D.t.G.left, W)) ∈ hW.fromSpec ⁻¹ᵁ D.t.G.left.basicOpen b := Iff.rfl
    rw [h1, hW.fromSpec_preimage_basicOpen]
    rfl
  obtain ⟨N, O, ρ, y, hN, hyN, hyw, hρ⟩ := GlobalTheory.T.torsion_point_valuation_ring_lift L D.t.G hS w hwc
  let C := AlgebraicClosure L
  let yO : Sp O ⟶ D.t.G.left := y.left
  have hyO : yO ≫ D.t.G.hom = spMap ρ := Over.w y
  have hyw' : yO (IsLocalRing.closedPoint O) = w := hyw
  have htop : ⊤ ≤ yO ⁻¹ᵁ W := top_le_of_closedPoint _ (by change yO _ ∈ W; rw [hyw']; exact hwW)
  have hi : ⊤ ≤ yO ⁻¹ᵁ (LB.LinComb D.t.PP.L (K := Fin 1) (fun _ => 𝟙 _) (fun _ => (n : ℤ))).U (fun _ => i) :=
    fun x hx => hWU (htop hx)
  haveI : Algebra.IsAlgebraic ℚ C := Algebra.IsAlgebraic.trans ℚ L C
  haveI : FaithfulSMul O C := (faithfulSMul_iff_algebraMap_injective O C).2 Subtype.val_injective
  obtain ⟨K, _, _, e, x', hx⟩ := GlobalTheory.T.algebraic_point_over_number_field C D.t.G.left (D.t.G.hom ≫ spMap (algebraMap ℤ (𝓞 L)))
    (spMap (algebraMap O C) ≫ yO)
  obtain ⟨c', hc⟩ := Spec.map_surjective (x' ≫ D.t.G.hom)
  let c : 𝓞 L →+* K := c'.hom
  have hc' : spMap c = x' ≫ D.t.G.hom := hc
  let yK : Over.mk (spMap c) ⟶ D.t.G := Over.homMk x' hc'.symm
  have hb : spMap e ≫ spMap c = spMap (algebraMap O C) ≫ spMap ρ := by
    rw [hc', ← Category.assoc, hx, Category.assoc, hyO]
  let yC : Over.mk (spMap e ≫ spMap c) ⟶ D.t.G := Over.homMk (spMap e ≫ x') (by
    change (spMap e ≫ x') ≫ D.t.G.hom = spMap e ≫ spMap c
    rw [hc', Category.assoc])
  have hyC : yC.left = spMap (algebraMap O C) ≫ y.left := hx
  let v : Over.mk (spMap e ≫ spMap c) ⟶ Over.mk (spMap ρ) := Over.homMk (spMap (algebraMap O C)) hb.symm
  have hvy : v ≫ y = yC := Over.OverMorphism.ext hyC.symm
  have hyCN : yC ^ N = 1 := by rw [← hvy, ← MonObj.comp_pow, hyN, MonObj.comp_one]
  let u : Over.mk (spMap e ≫ spMap c) ⟶ Over.mk (spMap c) := Over.homMk (spMap e) rfl
  have huy : u ≫ yK = yC := Over.OverMorphism.ext rfl
  have hyKN : yK ^ N = 1 := by
    have h1 : u ≫ yK ^ N = u ≫ 1 := by rw [MonObj.comp_pow, huy, hyCN, MonObj.comp_one]
    have h2 : spMap e ≫ (yK ^ N).left = spMap e ≫ (1 : Over.mk (spMap c) ⟶ D.t.G).left := congrArg (·.left) h1
    refine Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated (X := Sp K) D.t.G.hom ((Over.w _).trans (Over.w _).symm) (spMap e) h2)
  obtain ⟨⟨T, hT, -⟩, hmap⟩ := GlobalTheory.T.torsion_value_unique_base_change E H L D n s K (spMap c) yK N hN hyKN
  have hC := hmap C e yC T rfl hT
  have hI := Hy K c yK N T hT
  obtain ⟨ε, hε⟩ := GlobalTheory.T.torsion_point_line_bundle_unit E H L D n s O C ρ y N hN hyN i hi _ hb yC hyC (e T) hC
  have hρi : Function.Injective ρ := fun a b hab => by
    have h1 := congrArg (Subtype.val) hab
    have h2 : algebraMap L C (a : L) = algebraMap L C (b : L) := by
      rw [← hρ, ← hρ]; exact h1
    exact RingOfIntegers.ext ((algebraMap L C).injective h2)
  let ψ : Γ(D.t.G.left, W) →+* O := valR yO W htop
  have hψd : ψ (sc D.t.G.hom W d) = ρ d := valR_sc yO D.t.G.hom ρ hyO W htop d
  have hψf : ψ ((D.t.G.left.presheaf.map (homOfLE hWU).op).hom (s.f fun _ => i)) =
      valR yO _ hi (s.f fun _ => i) := valR_res yO hWU htop hi _
  refine ⟨O, inferInstance, inferInstance, ψ, fun b hb' => ?_, fun b hb' hu => ?_, ?_, ?_⟩
  · exact (valR_isUnit_iff yO W htop b).2 (by rw [hyw']; exact (hmem b).2 hb')
  · have := (valR_isUnit_iff yO W htop b).1 hu
    rw [hyw'] at this
    exact (hmem b).1 this hb'
  · have : ψ.comp (sc D.t.G.hom W) = ρ := RingHom.ext fun a => valR_sc yO D.t.G.hom ρ hyO W htop a
    rw [this]; exact hρi
  · rw [hψf, hψd]
    set θ : O := valR yO _ hi (s.f fun _ => i) with hθ
    have he : e (c d) = algebraMap O C (ρ d) := by
      have h1 : Spec.map (CommRingCat.ofHom (e.comp c)) = Spec.map (CommRingCat.ofHom ((algebraMap O C).comp ρ)) := by
        rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp]
        exact hb
      have h2 : e.comp c = (algebraMap O C).comp ρ := by
        have := Spec.map_injective h1
        exact congrArg CommRingCat.Hom.hom this
      exact congrArg (· d) h2
    have hr0 : algebraMap O C (ρ d) ≠ 0 := by
      intro h0
      have : ρ d = 0 := (FaithfulSMul.algebraMap_injective O C) (by rw [h0, map_zero])
      exact hd (hρi (by rw [this, map_zero]))
    have hI' : IsIntegral ℤ (e T / e (c d) ^ (N ^ 2)) := by
      have h1 := hI.map e.toIntAlgHom
      have h2 : e.toIntAlgHom (T / c d ^ (N ^ 2)) = e T / e (c d) ^ (N ^ 2) := by
        change e _ = _
        simp [map_div₀, map_pow]
      rwa [h2] at h1
    rw [he, hε] at hI'
    let z : C := algebraMap O C θ / algebraMap O C (ρ d)
    have hz1 : IsIntegral O (z ^ (N ^ 2) * algebraMap O C ε) := by
      have h2 : algebraMap O C (θ ^ (N ^ 2) * ε) / algebraMap O C (ρ d) ^ (N ^ 2) = z ^ (N ^ 2) * algebraMap O C ε := by
        simp only [z, map_mul, map_pow, div_pow]; ring
      rw [h2] at hI'
      exact hI'.tower_top
    have hz2 : IsIntegral O (z ^ (N ^ 2)) := by
      have h3 : z ^ (N ^ 2) = (z ^ (N ^ 2) * algebraMap O C ε) * algebraMap O C (ε⁻¹ : Oˣ) := by
        rw [_root_.mul_assoc, ← map_mul]; simp
      rw [h3]
      exact hz1.mul isIntegral_algebraMap
    have hz3 : IsIntegral O z := IsIntegral.of_pow (by positivity) hz2
    obtain ⟨c₀, hc₀⟩ := IsIntegrallyClosed.isIntegral_iff.1 hz3
    refine ⟨c₀, (FaithfulSMul.algebraMap_injective O C) ?_⟩
    rw [map_mul, hc₀, mul_comm]
    exact (div_mul_cancel₀ _ hr0).symm
end GlobalTheory.CompanionTheory.Ar.Sl.Reg
