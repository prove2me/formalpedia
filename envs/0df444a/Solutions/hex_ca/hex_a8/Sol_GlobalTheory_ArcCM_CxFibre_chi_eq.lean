-- Prove2me | solution 1 for GlobalTheory.ArcCM.CxFibre.chi_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:31:00.336646+00:00
-- url     : https://prove2.me/submissions/3249866b-02d1-4e27-9331-5bdb21e05d9c

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_8b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_PrimAn
import Definitions.hex_46.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstOfNormPeriodic
import Definitions.hex_c7.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsArcInTraceArc
import Definitions.hex_ab.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsInverseUnitTower
import Definitions.hex_15.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_FamilyUniformisationFibreTheta
import Definitions.hex_71.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RosatiAdjIffLamEq
import Definitions.hex_82.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RingActIffOAct
import Definitions.hex_8d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPullback
import Definitions.hex_67.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsOfCmTriplePullback
import Definitions.hex_3c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsHolUnifReparam
import Definitions.hex_5e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DeterminantConditionOfDiagonalCMAction
import Definitions.hex_0c.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsPELObjectOfPrimitivePeriodMapUniformised
import Definitions.hex_14.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HasGenPull
import Definitions.hex_78.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_TripleProductTorusPeriodicBounded
import Definitions.hex_16.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsSymmetricIffExistsGen
import Definitions.hex_23.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsComplexArcDatumCmFibre
import Theorems.hex_c0.hex_d9.Thm_Formalism_L2_Pj_ex_add
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_43.hex_3d.Thm_GlobalTheory_AnArc_chi_ne_zero
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_9e.hex_2f.Thm_GlobalTheory_FrameUnits_exists_period_norm_le
import Theorems.hex_64.hex_aa.Thm_GlobalTheory_FrameUnits_gen_linComb_in_frame
import Theorems.hex_41.hex_d7.Thm_GlobalTheory_FrameValue_chi_add
import Theorems.hex_4c.hex_c6.Thm_GlobalTheory_FrameValue_chi_ne_zero
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_df.hex_85.Thm_GlobalTheory_PullHermitian_exists_chart
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_3b.hex_c4.Thm_GlobalTheory_SelfCube_exists_chart
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_SymmetricSemicharacter_exists_chart
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_64.hex_b9.Thm_P2M_GlobalTheory_GtAn__y_apply_0bf7c0e9446a
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_4f.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_DVR_n4
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1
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
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] P2M_GlobalTheory_GtAn__y_apply_0bf7c0e9446a



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.ArcCM GlobalTheory.ArcCM.CxFibre
namespace GlobalTheory.ArcCM.CxFibre
theorem _root_.solution {G : Over (Sp ℂ)} [GrpObj G] {L : LB G.left} (hL : L.IsLB) (f : G ⟶ G)
    (w : LB.Gen (LB.LinComb L (K := Fin 4)
        ![(padd G (𝟙 _) f).left, 𝟙 G.left, f.left, (toUnit G ≫ η[G]).left] ![1, -2, -1, 2])) (hw : w.IsGen)
    {g : ℕ} (u : HolUnif G L g) (Hm : Matrix (Fin g) (Fin g) ℂ) (χ : u.Λ → ℂ) (h : u.IsAH Hm χ)
    (W : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)) (hW : ∀ z, u.ex (W z) = u.ex z ≫ f) (l m : u.Λ) (hm : (m : Fin g → ℂ) = W l) :
    χ l = Complex.exp (Real.pi * Complex.I * ((hermForm Hm l m).im : ℂ)) := by
  have he0 : u.ex 0 = 1 := (u.ker 0).2 u.Λ.zero_mem
  have per : ∀ a ∈ u.Λ, ∀ z, u.ex (z + a) = u.ex z := fun a ha z => by
    rw [u.ex_add, (u.ker a).2 ha, _root_.mul_one]
  obtain ⟨h1, κ, hκ, h2⟩ := FrameUnits.gen_linComb_in_frame u hL h (fun z => (u.ex z).left) u.hol
    (by
      obtain ⟨R, hR⟩ := FrameUnits.exists_period_norm_le u
      refine ⟨R, fun z => ?_⟩
      obtain ⟨l, hl, h⟩ := hR z
      exact ⟨l, fun w => by rw [per l hl], h⟩)
    _ _ ![LinearMap.id + W, LinearMap.id, W, 0]
    (by
      intro k z
      fin_cases k
      · exact congrArg (fun m => m.left) (show u.ex z ≫ (𝟙 _ * f) = u.ex (z + W z) by
          rw [MonObj.comp_mul, Category.comp_id, ← hW, u.ex_add])
      · exact Category.comp_id _
      · exact congrArg (fun m => m.left) (hW z).symm
      · exact congrArg (fun m => m.left) ((MonObj.comp_one (u.ex z)).trans he0.symm)) w hw
  obtain ⟨j, hj⟩ := PullHermitian.exists_chart (u.ex 0).left hL
  have hj' : ∀ a : u.Λ, ⊤ ≤ (u.ex a).left ⁻¹ᵁ L.U j := fun a => by
    rw [← zero_add (a : Fin g → ℂ), per _ a.2]; exact hj
  have e0 := h2 (fun _ => j) 0 (fun k => by rw [map_zero]; exact hj)
  have e1 := h2 (fun _ => j) l (fun k => by
    fin_cases k
    · simpa [hm] using hj' (l + m)
    · exact hj' l
    · simpa [hm] using hj' m
    · exact hj)
  have e2 : u.ex l = u.ex 0 := by rw [← zero_add (l : Fin g → ℂ), per _ l.2]
  rw [e2, e0] at e1
  have e3 := mul_left_cancel₀ hκ e1
  have hs := h1 l l
  have fr : ∀ a : u.Λ, u.fr j 0 = χ a * Complex.exp (Real.pi / 2 * hermForm Hm a a) * u.fr j a := fun a => by
    simpa [hermForm] using h.2.2.2 a j 0 hj
  have a1 := fr l
  have a2 := fr m
  have a3 := fr (l + m)
  rw [FrameValue.chi_add hL h l m] at a3
  have n0 := u.fr_ne j 0 hj
  have n1 := u.fr_ne j _ (hj' l)
  have n2 := u.fr_ne j _ (hj' m)
  have c1 := FrameValue.chi_ne_zero h l
  have c2 := FrameValue.chi_ne_zero h m
  simp only [Fin.prod_univ_four, Fin.sum_univ_four, map_zero] at e3 hs
  simp [← hm] at e3 hs
  have x : Complex.exp (Real.pi / 2 * hermForm Hm (l + m) (l + m)) =
      Complex.exp (Real.pi / 2 * hermForm Hm l l) ^ 2 * Complex.exp (Real.pi / 2 * hermForm Hm m m) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    have z : hermForm Hm 0 0 = 0 := by simp [hermForm]
    push_cast
    linear_combination (Real.pi / 2 : ℂ) * hs - Real.pi * z
  rw [Submodule.coe_add, x] at a3
  field_simp at e3
  have n3 := Complex.exp_ne_zero (Real.pi / 2 * hermForm Hm l l)
  have n4 := Complex.exp_ne_zero (Real.pi / 2 * hermForm Hm m m)
  have key : ∀ f₀ f₁ f₂ f₃ x y s a b : ℂ, x * y * a ^ 2 * b * f₁ ^ 2 * f₂ ≠ 0 → f₀ = x * a * f₁ → f₀ = y * b * f₂ →
      f₀ = x * y * s * (a ^ 2 * b) * f₃ → f₁ ^ 2 * f₂ = f₃ * f₀ ^ 2 → x = s := by
    intro f₀ f₁ f₂ f₃ x y s a b n p q r t
    refine mul_left_cancel₀ n ?_
    linear_combination (-(f₀ + x * a * f₁) * (y * b * f₂)) * p - f₀ ^ 2 * q + f₀ ^ 2 * r - x * y * s * a ^ 2 * b * t
  exact key _ _ _ _ _ _ _ _ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero c1 c2)
    (pow_ne_zero _ n3)) n4) (pow_ne_zero _ n1)) n2) a1 a2 a3 (by linear_combination e3.resolve_right n0)
end GlobalTheory.ArcCM.CxFibre
