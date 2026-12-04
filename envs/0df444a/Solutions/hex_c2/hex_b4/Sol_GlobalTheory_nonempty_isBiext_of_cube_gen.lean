-- Prove2me | solution 1 for GlobalTheory.nonempty_isBiext_of_cube_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:31:45.508417+00:00
-- url     : https://prove2.me/submissions/72115d2b-2949-499c-823e-e9bad86f2a5a

import Mathlib
import Definitions.hex_ef.hex_e3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartFH
import Definitions.hex_0c.hex_c7.Def_ReciprocityTheory_DualLattices_TowerZeroSurjective
import Definitions.hex_f4.hex_79.Def_ReciprocityTheory_DualLattices_LinPairStatement
import Definitions.hex_ab.hex_00.Def_ReciprocityTheory_DualLattices_LengthDegreeAbelianVariety
import Definitions.hex_ac.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_LePreimageOfNil
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_59.hex_e7.Def_ReciprocityTheory_DualLattices_SubMemOfCompat
import Definitions.hex_11.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_GenericFiberCubeInclusion
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_e3.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSeparatedOfIsQProjOver
import Definitions.hex_b5.hex_41.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_IsEigBasisIff
import Definitions.hex_77.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_AlWellDefSt
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_bb.hex_44.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_NonemptyIsBiextOfCubeGen
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_50.hex_dd.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_unique__84c95b4ccdb0
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_5c.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_neg
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_38.hex_83.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_AbelianSchemeGerms_isAbelianScheme_tensor
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_32.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_cub
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_f2.hex_37.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mul
import Theorems.hex_1d.hex_1d.Thm_ReciprocityTheory_PGsh_Up_MulStable_mul
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
import Theorems.hex_bc.hex_66.Thm_ReciprocityTheory_PGsh_Up_U3_exists_gen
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
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt


section
noncomputable section
namespace GlobalTheory.BiextOfCube
section SlopeTestRemainingChoices
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
private theorem BxTriv.mul {X Y : Scheme.{0}} {L : LB X} {F F' : ∀ (U : Type) [CommGroup U], ((Y ⟶ X) → U) → U}
    (a : BxTriv L Y F) (b : BxTriv L Y F') : BxTriv L Y (fun U _ h => F U h * F' U h) := by
  obtain ⟨K, _, φ, ε, t, ht, e⟩ := a
  obtain ⟨K', _, φ', ε', t', ht', e'⟩ := b
  exact ⟨K ⊕ K', inferInstance, _, _, LB.mulGen L _ _ _ _ t t', DVR.mulGen_isGen _ _ _ _ _ _ _ ht ht',
    fun U _ h => (Fintype.prod_sum_type _).trans (congrArg₂ (· * ·) (e U h) (e' U h))⟩
private theorem BxTriv.inv {X Y : Scheme.{0}} {L : LB X} {F : ∀ (U : Type) [CommGroup U], ((Y ⟶ X) → U) → U}
    (a : BxTriv L Y F) : BxTriv L Y (fun U _ h => (F U h)⁻¹) := by
  obtain ⟨K, _, φ, ε, t, ht, e⟩ := a
  refine ⟨K, inferInstance, _, _, LB.invGen L _ _ t, DVR.invGen_isGen _ _ _ _ ht, fun U _ h => ?_⟩
  show _ = (F U h)⁻¹
  rw [← e U h]
  simp only [zpow_neg, Finset.prod_inv_distrib]
private theorem BxTriv.gen {X Y : Scheme.{0}} {L : LB X} (hL : L.IsLB)
    {F : ∀ (U : Type) [CommGroup U], ((Y ⟶ X) → U) → U} (a : BxTriv L Y F) {K : Type} [Fintype K]
    {φ : K → (Y ⟶ X)} {ε : K → ℤ}
    (hF : ∀ (U : Type) [CommGroup U] (h : (Y ⟶ X) → U), F U h = ∏ k, h (φ k) ^ ε k) :
    ∃ t : LB.Gen (LB.LinComb L φ ε), t.IsGen := by
  obtain ⟨K', _, φ', ε', t, ht, e⟩ := a
  obtain ⟨t', ht', -⟩ := exists_gen hL (φ' := φ) (ε' := ε) (fun U _ h => (e U h).trans (hF U h)) t ht
  exact ⟨t', ht'⟩
private theorem bx_norm {X Y W S₀ : Scheme.{0}} {L : LB X} (hL : L.IsLB) {K : Type} [Fintype K] {φ : K → (Y ⟶ X)}
    {ε : K → ℤ} (t : LB.Gen (LB.LinComb L φ ε)) (ht : t.IsGen) (p : Y ⟶ S₀) (e : S₀ ⟶ Y) (he : e ≫ p = 𝟙 _)
    {f : W ⟶ X} (a : (L.pull f).Gen) (ha : a.IsGen) (o : S₀ ⟶ W)
    (h₀ : ∀ (U : Type) [CommGroup U] (h : (S₀ ⟶ X) → U), ∏ k, h (e ≫ φ k) ^ ε k = (h (o ≫ f))⁻¹) :
    ∃ t' : LB.Gen (LB.LinComb L φ ε), t'.IsGen ∧ ∀ y J, Good L y J → val t' e y J = (val a o y J)⁻¹ := by
  obtain ⟨t', ht', hv⟩ := exists_gen hL (φ' := φ) (ε' := ε) (fun U _ h => by
      refine (DVR.prod_sum₂ (K := K) (K' := K ⊕ PUnit) (U := U) _ (c := ∏ k, h (φ k) ^ ε k) rfl
        (DVR.prod_neg _ _ (DVR.prod_sum₂ (K := K) (K' := PUnit) (U := U) _
          ((Finset.prod_congr rfl fun k _ => by rw [Category.assoc]; rfl).trans (h₀ U fun q => h (p ≫ q)))
          (c' := h (p ≫ o ≫ f)) (by rw [Fintype.prod_unique, ← Category.assoc]; exact zpow_one _)))).trans ?_
      simp)
    (LB.mulGen L _ _ _ _ t (LB.invGen L _ _ (LB.mulGen L _ _ _ _ (LB.pullGen L _ _ t (p ≫ e))
      (LB.pullGen L _ _ a (p ≫ o)))))
    (DVR.mulGen_isGen _ _ _ _ _ _ _ ht (DVR.invGen_isGen _ _ _ _ (DVR.mulGen_isGen _ _ _ _ _ _ _
      (DVR.pullGen_isGen _ _ _ _ ht _) (DVR.pullGen_isGen _ _ _ _ ha _))))
  refine ⟨t', ht', fun y J hJ => ?_⟩
  rw [hv _ e y J hJ, val_mul hJ, val_inv, val_mul hJ, val_pull hJ, val_pull hJ, ← Category.assoc, ← Category.assoc,
    he, Category.id_comp, Category.id_comp, mul_inv, mul_inv_cancel_left]
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A]
private theorem bx_lift_mul {T : Over S} (a b c d : T ⟶ A) :
    (lift a b : T ⟶ A ⊗ A) * lift c d = lift (a * c) (b * d) := by
  ext
  · rw [MonObj.mul_comp]; simp
  · rw [MonObj.mul_comp]; simp
private theorem bx_lift_one {T : Over S} : (1 : T ⟶ A ⊗ A) = lift 1 1 := by
  ext
  · rw [MonObj.one_comp]; simp
  · rw [MonObj.one_comp]; simp
private theorem bx_prod₁ {T : Over S} (a b c : T ⟶ A) {U : Type} [CommGroup U] (h : (T.left ⟶ (G2 A).left) → U) :
    ∏ k, h ((lift a (lift b c)).left ≫ law1φ A (x3 A 0) (x3 A 1) (x3 A 2) k) ^ lawε k =
      h (lift (a * b) c).left * (h (lift a c).left)⁻¹ * (h (lift b c).left)⁻¹ := by
  have r₀ : lift a (lift b c) ≫ x3 A 0 = a := by simp [x3]
  have r₁ : lift a (lift b c) ≫ x3 A 1 = b := by simp [x3]
  have r₂ : lift a (lift b c) ≫ x3 A 2 = c := by simp [x3]
  have s : lift a (lift b c) ≫ padd A (x3 A 0) (x3 A 1) = a * b := (MonObj.comp_mul _ _ _).trans (by rw [r₀, r₁])
  refine (Fintype.prod_equiv Equiv.ulift _ (fun i : Fin 3 => h ((lift a (lift b c)).left ≫
    law1φ A (x3 A 0) (x3 A 1) (x3 A 2) ⟨i⟩) ^ lawε ⟨i⟩) (fun _ => rfl)).trans ?_
  rw [Fin.prod_univ_three]
  show h (lift a (lift b c) ≫ lift (padd A (x3 A 0) (x3 A 1)) (x3 A 2)).left ^ (1 : ℤ) *
    h (lift a (lift b c) ≫ lift (x3 A 0) (x3 A 2)).left ^ (-1 : ℤ) *
    h (lift a (lift b c) ≫ lift (x3 A 1) (x3 A 2)).left ^ (-1 : ℤ) = _
  rw [comp_lift, comp_lift, comp_lift, s, r₀, r₁, r₂]
  simp only [zpow_neg, zpow_one]
private theorem bx_prod₂ {T : Over S} (a b c : T ⟶ A) {U : Type} [CommGroup U] (h : (T.left ⟶ (G2 A).left) → U) :
    ∏ k, h ((lift a (lift b c)).left ≫ law2φ A (x3 A 0) (x3 A 1) (x3 A 2) k) ^ lawε k =
      h (lift a (b * c)).left * (h (lift a b).left)⁻¹ * (h (lift a c).left)⁻¹ := by
  have r₀ : lift a (lift b c) ≫ x3 A 0 = a := by simp [x3]
  have r₁ : lift a (lift b c) ≫ x3 A 1 = b := by simp [x3]
  have r₂ : lift a (lift b c) ≫ x3 A 2 = c := by simp [x3]
  have s : lift a (lift b c) ≫ padd A (x3 A 1) (x3 A 2) = b * c := (MonObj.comp_mul _ _ _).trans (by rw [r₁, r₂])
  refine (Fintype.prod_equiv Equiv.ulift _ (fun i : Fin 3 => h ((lift a (lift b c)).left ≫
    law2φ A (x3 A 0) (x3 A 1) (x3 A 2) ⟨i⟩) ^ lawε ⟨i⟩) (fun _ => rfl)).trans ?_
  rw [Fin.prod_univ_three]
  show h (lift a (lift b c) ≫ lift (x3 A 0) (padd A (x3 A 1) (x3 A 2))).left ^ (1 : ℤ) *
    h (lift a (lift b c) ≫ lift (x3 A 0) (x3 A 1)).left ^ (-1 : ℤ) *
    h (lift a (lift b c) ≫ lift (x3 A 0) (x3 A 2)).left ^ (-1 : ℤ) = _
  rw [comp_lift, comp_lift, comp_lift, s, r₀, r₁, r₂]
  simp only [zpow_neg, zpow_one]
private theorem bx_id₃ : lift (x3 A 0) (lift (x3 A 1) (x3 A 2)) = 𝟙 (G3 A) := by
  ext <;> simp [x3]
private theorem bx_self₁ {U : Type} [CommGroup U] (h : ((G3 A).left ⟶ (G2 A).left) → U) :
    ∏ k, h (law1φ A (x3 A 0) (x3 A 1) (x3 A 2) k) ^ lawε k =
      h (lift (x3 A 0 * x3 A 1) (x3 A 2)).left * (h (lift (x3 A 0) (x3 A 2)).left)⁻¹ *
        (h (lift (x3 A 1) (x3 A 2)).left)⁻¹ := by
  have := bx_prod₁ (x3 A 0) (x3 A 1) (x3 A 2) h
  rw [bx_id₃] at this
  simpa only [Over.id_left, Category.id_comp] using this
private theorem bx_self₂ {U : Type} [CommGroup U] (h : ((G3 A).left ⟶ (G2 A).left) → U) :
    ∏ k, h (law2φ A (x3 A 0) (x3 A 1) (x3 A 2) k) ^ lawε k =
      h (lift (x3 A 0) (x3 A 1 * x3 A 2)).left * (h (lift (x3 A 0) (x3 A 1)).left)⁻¹ *
        (h (lift (x3 A 0) (x3 A 2)).left)⁻¹ := by
  have := bx_prod₂ (x3 A 0) (x3 A 1) (x3 A 2) h
  rw [bx_id₃] at this
  simpa only [Over.id_left, Category.id_comp] using this
private theorem bx_laws {P : LB (A ⊗ A).left} (hP : P.IsLB) (θ : LB.Gen (Theta (A ⊗ A) P)) (hθ : θ.IsGen)
    (a : (P.pull (lift (1 : A ⟶ A) (𝟙 A)).left).Gen) (ha : a.IsGen)
    (b : (P.pull (lift (𝟙 A) (1 : A ⟶ A)).left).Gen) (hb : b.IsGen) :
    ∃ (l₁ : LB.Gen (LB.LinComb P (law1φ A (x3 A 0) (x3 A 1) (x3 A 2)) lawε))
      (l₂ : LB.Gen (LB.LinComb P (law2φ A (x3 A 0) (x3 A 1) (x3 A 2)) lawε)), l₁.IsGen ∧ l₂.IsGen ∧
      ∀ y J, Good P y J → val l₁ (lift (1 : 𝟙_ (Over S) ⟶ A) (lift 1 1)).left y J =
        val l₂ (lift (1 : 𝟙_ (Over S) ⟶ A) (lift 1 1)).left y J := by
  have Ta : ∀ y : G3 A ⟶ A, BxTriv P (G3 A).left (fun U _ h => h (lift 1 y).left) := fun y =>
    BxTriv.pull a ha y.left (by rw [← Over.comp_left, comp_lift, MonObj.comp_one, Category.comp_id])
  have Tb : ∀ y : G3 A ⟶ A, BxTriv P (G3 A).left (fun U _ h => h (lift y 1).left) := fun y =>
    BxTriv.pull b hb y.left (by rw [← Over.comp_left, comp_lift, MonObj.comp_one, Category.comp_id])
  have Tθ : ∀ x x' y : G3 A ⟶ A ⊗ A, BxTriv P (G3 A).left (fun U _ h =>
      h (x * x' * y).left * (h (x * x').left)⁻¹ * (h (x * y).left)⁻¹ * (h (x' * y).left)⁻¹ * h x.left * h x'.left *
        h y.left * (h (1 : G3 A ⟶ A ⊗ A).left)⁻¹) := fun x x' y =>
    ⟨thK, inferInstance, _, _, LB.pullGen P (thφ (A ⊗ A) (x3 (A ⊗ A))) thε θ (lift x (lift x' y)).left,
      DVR.pullGen_isGen _ _ _ _ hθ _, fun U _ h => prod_cub x x' y h⟩
  obtain ⟨t₁, h₁⟩ := ((Tθ (lift (x3 A 0) 1) (lift (x3 A 1) 1) (lift 1 (x3 A 2))).mul
      (((Tb (x3 A 0 * x3 A 1)).mul (Ta 1)).mul (((Tb (x3 A 0)).mul (Tb (x3 A 1))).mul (Ta (x3 A 2))).inv)).gen hP
      (φ := law1φ A (x3 A 0) (x3 A 1) (x3 A 2)) (ε := lawε) (fun U _ h => by
        rw [bx_self₁]
        simp only [bx_lift_mul, _root_.mul_one, _root_.one_mul, bx_lift_one (T := G3 A)]
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_inv]
        abel)
  obtain ⟨t₂, h₂⟩ := ((Tθ (lift (x3 A 0) 1) (lift 1 (x3 A 1)) (lift 1 (x3 A 2))).mul
      (((Ta (x3 A 1 * x3 A 2)).mul (Ta 1)).mul (((Tb (x3 A 0)).mul (Ta (x3 A 1))).mul (Ta (x3 A 2))).inv)).gen hP
      (φ := law2φ A (x3 A 0) (x3 A 1) (x3 A 2)) (ε := lawε) (fun U _ h => by
        rw [bx_self₂]
        simp only [bx_lift_mul, _root_.mul_one, _root_.one_mul, bx_lift_one (T := G3 A)]
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_inv]
        abel)
  have o : (1 : 𝟙_ (Over S) ⟶ A).left ≫ (lift (1 : A ⟶ A) (𝟙 A)).left = (lift (1 : 𝟙_ (Over S) ⟶ A) 1).left := by
    rw [← Over.comp_left, comp_lift, MonObj.comp_one, Category.comp_id]
  obtain ⟨l₁, g₁, v₁⟩ := bx_norm hP t₁ h₁ (G3 A).hom (lift (1 : 𝟙_ (Over S) ⟶ A) (lift 1 1)).left (Over.w _) a ha
    (1 : 𝟙_ (Over S) ⟶ A).left (fun U _ h => by
      refine (bx_prod₁ (A := A) (T := 𝟙_ (Over S)) 1 1 1 h).trans (Eq.trans ?_ (congrArg (fun q => (h q)⁻¹) o.symm))
      rw [_root_.mul_one, mul_inv_cancel, _root_.one_mul])
  obtain ⟨l₂, g₂, v₂⟩ := bx_norm hP t₂ h₂ (G3 A).hom (lift (1 : 𝟙_ (Over S) ⟶ A) (lift 1 1)).left (Over.w _) a ha
    (1 : 𝟙_ (Over S) ⟶ A).left (fun U _ h => by
      refine (bx_prod₂ (A := A) (T := 𝟙_ (Over S)) 1 1 1 h).trans (Eq.trans ?_ (congrArg (fun q => (h q)⁻¹) o.symm))
      rw [_root_.mul_one, mul_inv_cancel, _root_.one_mul])
  exact ⟨l₁, l₂, g₁, g₂, fun y J hJ => (v₁ y J hJ).trans (v₂ y J hJ).symm⟩
private theorem bx_corr {X : Scheme.{0}} {L : LB X} (hL : L.IsLB) {T : Over S} (e : 𝟙_ (Over S) ⟶ T)
    (hp : Function.Surjective T.hom.appTop.hom) {K K' : Type} [Fintype K] [Fintype K']
    {φ : K → (T.left ⟶ X)} {ε : K → ℤ} {φ' : K' → (T.left ⟶ X)} {ε' : K' → ℤ}
    {u : LB.Gen (LB.LinComb L φ ε)} {u' : LB.Gen (LB.LinComb L φ' ε')} (hu : u.IsGen) (hu' : u'.IsGen)
    (hF : FormEq φ' ε' φ ε) (h : ∀ y J, Good L y J → val u e.left y J = val u' e.left y J) :
    LB.Gen.Corr L φ ε φ' ε' u u' :=
  corr_of_val hL fun y J hJ => gen_unique' hL hF T.hom e.left (Over.w e) hp hu hu' h _ _ y J hJ
private theorem bx_val {X : Scheme.{0}} {L : LB X} {K : Type} [Fintype K] {φ : K → ((G3 A).left ⟶ X)} {ε : K → ℤ}
    (l : LB.Gen (LB.LinComb L φ ε)) {T : Over S} (e : 𝟙_ (Over S) ⟶ T) {a b c : T ⟶ A} (ha : e ≫ a = 1)
    (hb : e ≫ b = 1) (hc : e ≫ c = 1) {y} {J} (hJ : Good L y J) :
    val (LB.pullGen L φ ε l (lift a (lift b c)).left) e.left y J =
      val l (lift (1 : 𝟙_ (Over S) ⟶ A) (lift 1 1)).left y J := by
  refine (val_pull hJ _ _ _).trans ?_
  rw [← Over.comp_left, comp_lift, comp_lift, ha, hb, hc]
private theorem bx_padd {T : Over S} (a b : T ⟶ A) : padd A a b = a * b := rfl
private theorem bx_exist (hG : Out.GlobalFnsSt) (hA : IsAbelianScheme A) {P : LB (A ⊗ A).left} (hP : P.IsLB)
    (θ : LB.Gen (Theta (A ⊗ A) P)) (hθ : θ.IsGen)
    (a : (P.pull (lift (1 : A ⟶ A) (𝟙 A)).left).Gen) (ha : a.IsGen)
    (b : (P.pull (lift (𝟙 A) (1 : A ⟶ A)).left).Gen) (hb : b.IsGen) : Nonempty (IsBiext A P) := by
  obtain ⟨l₁, l₂, g₁, g₂, v⟩ := bx_laws hP θ hθ a ha b hb
  have A₂ := AbelianSchemeGerms.isAbelianScheme_tensor A A hA hA
  have A₃ := AbelianSchemeGerms.isAbelianScheme_tensor A _ hA A₂
  have s₃ : Function.Surjective (G3 A).hom.appTop.hom := (hG _ _ A₃).2
  have s₄ : Function.Surjective (G4 A).hom.appTop.hom := (hG _ _ (AbelianSchemeGerms.isAbelianScheme_tensor A _ hA A₃)).2
  let e₃ : 𝟙_ (Over S) ⟶ G3 A := lift 1 (lift 1 1)
  let e₄ : 𝟙_ (Over S) ⟶ G4 A := lift 1 (lift 1 (lift 1 1))
  have c₃ : ∀ i, e₃ ≫ x3 A i = 1 := fun i => by fin_cases i <;> simp [e₃, x3]
  have c₄ : ∀ i, e₄ ≫ x4 A i = 1 := fun i => by fin_cases i <;> simp [e₄, x4]
  have d₄ : ∀ i j, e₄ ≫ padd A (x4 A i) (x4 A j) = 1 := fun i j =>
    (MonObj.comp_mul _ _ _).trans (by rw [c₄, c₄, _root_.mul_one])
  have p₁ := fun {T : Over S} (f : T ⟶ G3 A) => DVR.pullGen_isGen _ _ _ _ g₁ f.left
  have p₂ := fun {T : Over S} (f : T ⟶ G3 A) => DVR.pullGen_isGen _ _ _ _ g₂ f.left
  refine ⟨⟨hP, l₁, l₂, g₁, g₂, ?_, ?_, ?_, ?_, ?_⟩⟩
  · refine bx_corr hP e₄ s₄ (DVR.mulGen_isGen _ _ _ _ _ _ _ (p₁ _) (p₁ _)) (DVR.mulGen_isGen _ _ _ _ _ _ _ (p₁ _) (p₁ _))
      (fun U _ h => ?_) (fun y J hJ => ?_)
    · refine ((Fintype.prod_sum_type _).trans (congrArg₂ (· * ·) (bx_prod₁ _ _ _ h) (bx_prod₁ _ _ _ h))).trans
        (Eq.trans ?_ ((Fintype.prod_sum_type _).trans (congrArg₂ (· * ·) (bx_prod₁ _ _ _ h) (bx_prod₁ _ _ _ h))).symm)
      simp only [bx_padd, _root_.mul_assoc (x4 A 0)]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv]
      abel
    · exact ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) (bx_val l₁ e₄ (d₄ _ _) (c₄ _) (c₄ _) hJ)
        (bx_val l₁ e₄ (c₄ _) (c₄ _) (c₄ _) hJ))).trans ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·)
        (bx_val l₁ e₄ (c₄ _) (d₄ _ _) (c₄ _) hJ) (bx_val l₁ e₄ (c₄ _) (c₄ _) (c₄ _) hJ))).symm
  · refine bx_corr hP e₃ s₃ g₁ (p₁ _) (fun U _ h => ?_)
      (fun y J hJ => (bx_val l₁ e₃ (c₃ _) (c₃ _) (c₃ _) hJ).symm)
    refine (bx_prod₁ _ _ _ h).trans (Eq.trans ?_ (bx_self₁ h).symm)
    rw [_root_.mul_comm (x3 A 1), mul_right_comm]
  · refine bx_corr hP e₄ s₄ (DVR.mulGen_isGen _ _ _ _ _ _ _ (p₂ _) (p₂ _)) (DVR.mulGen_isGen _ _ _ _ _ _ _ (p₂ _) (p₂ _))
      (fun U _ h => ?_) (fun y J hJ => ?_)
    · refine ((Fintype.prod_sum_type _).trans (congrArg₂ (· * ·) (bx_prod₂ _ _ _ h) (bx_prod₂ _ _ _ h))).trans
        (Eq.trans ?_ ((Fintype.prod_sum_type _).trans (congrArg₂ (· * ·) (bx_prod₂ _ _ _ h) (bx_prod₂ _ _ _ h))).symm)
      simp only [bx_padd, _root_.mul_assoc (x4 A 1)]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv]
      abel
    · exact ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) (bx_val l₂ e₄ (c₄ _) (d₄ _ _) (c₄ _) hJ)
        (bx_val l₂ e₄ (c₄ _) (c₄ _) (c₄ _) hJ))).trans ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·)
        (bx_val l₂ e₄ (c₄ _) (c₄ _) (d₄ _ _) hJ) (bx_val l₂ e₄ (c₄ _) (c₄ _) (c₄ _) hJ))).symm
  · refine bx_corr hP e₃ s₃ g₂ (p₂ _) (fun U _ h => ?_)
      (fun y J hJ => (bx_val l₂ e₃ (c₃ _) (c₃ _) (c₃ _) hJ).symm)
    refine (bx_prod₂ _ _ _ h).trans (Eq.trans ?_ (bx_self₂ h).symm)
    rw [_root_.mul_comm (x3 A 2), mul_right_comm]
  · refine bx_corr hP e₄ s₄
      (DVR.mulGen_isGen _ _ _ _ _ _ _ (DVR.mulGen_isGen _ _ _ _ _ _ _ (p₁ _) (p₂ _)) (p₂ _))
      (DVR.mulGen_isGen _ _ _ _ _ _ _ (DVR.mulGen_isGen _ _ _ _ _ _ _ (p₂ _) (p₁ _)) (p₁ _))
      (fun U _ h => ?_) (fun y J hJ => ?_)
    · refine ((Fintype.prod_sum_type _).trans (congrArg₂ (· * ·) ((Fintype.prod_sum_type _).trans
          (congrArg₂ (· * ·) (bx_prod₂ _ _ _ h) (bx_prod₁ _ _ _ h))) (bx_prod₁ _ _ _ h))).trans
        (Eq.trans ?_ ((Fintype.prod_sum_type _).trans (congrArg₂ (· * ·) ((Fintype.prod_sum_type _).trans
          (congrArg₂ (· * ·) (bx_prod₁ _ _ _ h) (bx_prod₂ _ _ _ h))) (bx_prod₂ _ _ _ h))).symm)
      simp only [bx_padd]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv]
      abel
    · refine ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·)
        (bx_val l₁ e₄ (c₄ _) (c₄ _) (d₄ _ _) hJ) (bx_val l₂ e₄ (c₄ _) (c₄ _) (c₄ _) hJ)))
        (bx_val l₂ e₄ (c₄ _) (c₄ _) (c₄ _) hJ))).trans (Eq.trans ?_
        ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·)
        (bx_val l₂ e₄ (d₄ _ _) (c₄ _) (c₄ _) hJ) (bx_val l₁ e₄ (c₄ _) (c₄ _) (c₄ _) hJ)))
        (bx_val l₁ e₄ (c₄ _) (c₄ _) (c₄ _) hJ))).symm)
      rw [v y J hJ]
end SlopeTestRemainingChoices
end GlobalTheory.BiextOfCube
namespace GlobalTheory
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry TensorProduct Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.Be2 GlobalTheory.ChF
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
attribute [local instance] Over.cartesianMonoidalCategory
end GlobalTheory
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry TensorProduct Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.Be2 GlobalTheory.ChF
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory
theorem _root_.solution : ∀ (S : Scheme.{0}) (A : Over S) [GrpObj A] [IsCommMonObj A], IsAbelianScheme A → ∀ P : LB (A ⊗ A).left, P.IsLB → (∃ θ : LB.Gen (Theta (A ⊗ A) P), θ.IsGen) → (∃ t : (P.pull (lift (1 : A ⟶ A) (𝟙 A)).left).Gen, t.IsGen) → (∃ t : (P.pull (lift (𝟙 A) (1 : A ⟶ A)).left).Gen, t.IsGen) → Nonempty (IsBiext A P) := by
  intro S A _ _ hA P hP ⟨θ, hθ⟩ ⟨a, ha⟩ ⟨b, hb⟩
  exact BiextOfCube.bx_exist GlobalTheory.firstFiveLaws.1.globalFns hA hP θ hθ a ha b hb
end GlobalTheory
