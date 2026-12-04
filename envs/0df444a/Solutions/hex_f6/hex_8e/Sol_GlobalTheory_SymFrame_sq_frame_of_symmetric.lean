-- Prove2me | solution 1 for GlobalTheory.SymFrame.sq_frame_of_symmetric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:34:18.156878+00:00
-- url     : https://prove2.me/submissions/fbf3c410-3772-4abe-a8c0-b23267824887

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_66.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FamEqOfCoefEq
import Definitions.hex_a6.hex_18.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalOfIsTwistPull
import Definitions.hex_09.hex_88.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpBijFAndExpandsFLin
import Definitions.hex_68.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsNsmulAndNeg
import Definitions.hex_5f.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpansionPullbackSectionEndomorphismStatement
import Definitions.hex_de.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFamOfReps
import Definitions.hex_2d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FrameSqEqOfSymmetricThetaElement
import Theorems.hex_e1.hex_b8.Thm_GlobalTheory_SymFrame_exists_sval_ne_zero
import Theorems.hex_47.hex_eb.Thm_GlobalTheory_SymFrame_exists_normW
import Theorems.hex_31.hex_c2.Thm_GlobalTheory_SymFrame_canon_identity
import Theorems.hex_e8.hex_98.Thm_GlobalTheory_SymFrame_exists_twist
import Theorems.hex_e7.hex_ec.Thm_GlobalTheory_SymFrame_exists_norm_sym
import Theorems.hex_76.hex_a6.Thm_GlobalTheory_SymFrame_isTwistPull_of_sym
import Theorems.hex_f4.hex_ab.Thm_GlobalTheory_SymFrame_phi_at
import Theorems.hex_6e.hex_f5.Thm_GlobalTheory_SymFrame_val_rigT_zero
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_b4.hex_17.Thm_GlobalTheory_Cartier_SecMaps_isGen
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a6.hex_a1.Thm_GlobalTheory_FamFree_exists_fam_single
import Theorems.hex_31.hex_90.Thm_GlobalTheory_FamFree_exists_sec_ne_zero
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_26.hex_5f.Thm_GlobalTheory_IntEnd_exists_nsmul_and_neg
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_14.hex_3c.Thm_GlobalTheory_T_expansion_pullback_section_endomorphism
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_d9.hex_78.Thm_GlobalTheory_UT_CoefBasic_coef_basic
import Theorems.hex_05.hex_1f.Thm_GlobalTheory_UT_CoefBasic_cstH_surj
import Theorems.hex_db.hex_c3.Thm_GlobalTheory_UT_CoefBasic_isCoef_coef
import Theorems.hex_7b.hex_f3.Thm_GlobalTheory_UT_CoefBasic_prod_line
import Theorems.hex_86.hex_d7.Thm_GlobalTheory_UT_EvalZero_exists_normW
import Theorems.hex_65.hex_c4.Thm_GlobalTheory_UT_expBijF_and_expandsF_lin
import Theorems.hex_b5.hex_29.Thm_GlobalTheory_UT_gt_onto_divisible_kernel
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_61.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_neg
import Theorems.hex_45.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cPoint_add
import Theorems.hex_21.hex_51.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cPoint_y
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_ad.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_powGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_5f.hex_1e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cPoint_zero
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_89.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_eB
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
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
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.SymFrame
variable {R : Type} [CommRing R] [IsDomain R]
namespace GlobalTheory.SymFrame
theorem _root_.solution : LL → AllUF fun {R} _ _ {I} {D} {A} {G} _ _ U F _ _ => ∀ (N : ℕ), 1 ≤ N → ∀ (p : QkPt D.toPre F N) (θ : ThetaGrp A.A A.L (N : ℤ) (TFK (R := R) F)) (w₀ : W0 U.toUnifPre) (w : Frm D.toPre F N p.g.b), w₀.IsGen → w.IsGen → (∀ t t' s s', U.ExpandsF F N w₀ t s → U.ExpandsF F N w₀ t' s' → IsActOf A.A A.L N θ t t' → PhiRel D.toPre F N p w s s') → (∃ nu : LB.Gen (negLB A.A A.L N (TFK (R := R) F)), nu.IsGen ∧ LB.Gen.Corr A.L _ _ _ _ (symGen A.A A.L N θ nu) (LB.oneGen A.L)) → ∀ ν : LB.Gen (LB.LinComb D.toPre.P.L (K := Fin 4) ![(𝟙 D.toPre.P.A ^ (N + 1)).left, (𝟙 D.toPre.P.A ^ N).left, 𝟙 _, (1 : D.toPre.P.A ⟶ D.toPre.P.A).left] ![1, -1, -(2 * (N : ℤ) + 1), 2 * (N : ℤ) + 1]), Normd ν → ∀ z J, Good D.toPre.P.L z J → val w (𝟙 _) z J ^ 2 = val (p.g.s p.y) (𝟙 _) z J * val ν p.g.b.left z J := by
  intro hL R _ _ _ I hA D A G _ _ hS U F _ _ _ N hN p θ w₀ w hw₀ hw hΦ ⟨nu, hnu, hsym⟩ ν hν z J hJ
  have hG := hL.1.globalFns
  have C : IsCub (th D.toPre (T := TF (R := R) F) z J) := isCub_cubV D.toPre.cub hJ
  obtain ⟨ρ, hρ⟩ := exists_normW U.toUnifPre w₀ hw₀
  obtain ⟨-, E, eG, eA, eB, eh, eAct⟩ := IntEnd.exists_nsmul_and_neg hL R I hA D A G hS U
  obtain ⟨α, hα, hαs, hα₁⟩ := exists_norm_sym A.A A.isLB θ nu hnu hsym
  obtain ⟨β, hβ, -⟩ := exists_gen U.LG.isLB (φ' := ![𝟙 _, E.aG.left]) (ε' := ![(N : ℤ), -(N : ℤ)]) (fun V _ h => by
      rw [eG, Hom.inv_def, Category.id_comp]
      simp [Fin.prod_univ_two, mul_comm])
    (GeneratorPullback.powGen U.LG.L _ _ (LB.invGen U.LG.L _ _ U.symG) N) (powGen_isGen _ _ _ _ (invGen_isGen _ _ _ _ U.symG_gen) N)
  obtain ⟨⟨κ, hκ⟩, hP⟩ := GlobalTheory.T.expansion_pullback_section_endomorphism hL R I hA D A G hS U F E
    (fun a b e => neg_injective ((eh a).symm.trans (e.trans (eh b)))) N N hN hN ⟨β, hβ⟩
  have hP' := hP w₀ ρ hρ (negT A.A _) (snd _ _ ≫ ι[A.A]) (lift_snd _ _) (lift_fst _ _)
    (by rw [eA, Hom.inv_def, Category.id_comp]) α hα (corr_of_val A.isLB fun y J' hJ' => by
      refine (val_pull hJ' _ _ _).trans (Eq.trans ?_ (val_rigT_zero _ _ _ _ _ (sub_self _) _ _ _).symm)
      rw [Category.id_comp]
      exact hα₁ y J' hJ')

  have neg : ∀ (t t' : SecA A F N) s s', U.ExpandsF F N w₀ t s → U.ExpandsF F N w₀ t' s' →
      IsTwistPull A.A A.L (negT A.A _) (snd _ _ ≫ ι[A.A]) (lift_snd _ _) N N α t t' → ∀ χ χ', χ + χ' = 0 →
      ∀ x : TF (R := R) F ⟶ D.toPre.P.A, sval (s'.s χ') (lift (𝟙 _) x).left z J =
        sval (s.s χ) (lift (𝟙 _) x⁻¹).left z J * (val κ x.left z J * th D.toPre z J (cP _ _ χ) x x⁻¹ *
          (th D.toPre z J (cP _ _ χ) (cP _ _ χ') x)⁻¹).val := by
    intro t t' s s' hs hs' ht χ χ' hχ x
    obtain ⟨g, rfl⟩ := (gt_onto_divisible_kernel hL R I hA D F).1 x
    obtain ⟨b', v'⟩ : (TorusExt.gtNeg g).b = g.b⁻¹ ∧ ∀ χ y J, Good D.toPre.P.L y J →
      TorusExt.charVal (TorusExt.gtNeg g) χ y J = (TorusExt.charVal g χ y J)⁻¹ *
        th D.toPre y J (cP D.toPre _ χ) g.b g.b⁻¹ := (TorusExt.exists_neg g).choose_spec
    have act : E.Act g (TorusExt.gtNeg g) := (eAct F _ _).2
      ⟨_, TorusExt.isZero_gtZero, TorusExt.gtAdd_neg g ▸ TorusExt.isAdd_gtAdd g _⟩
    obtain ⟨ω, hω⟩ := (CoefBasic.coef_basic R D.toPre F N g).1
    obtain ⟨ω', hω', vω⟩ := exists_gen D.toPre.P.isLB (φ' := DegPre.lineφ D.toPre F (TorusExt.gtNeg g).b)
      (ε' := DegPre.lineε N) (fun V _ h => by
        refine (prod_sum₂ (K := Fin 2) (K' := Fin 3) (U := V) _ (CoefBasic.prod_line N g.b h) rfl).trans ?_
        rw [CoefBasic.prod_line, act.1]
        simp [Fin.prod_univ_succ, _root_.mul_assoc])
      (LB.mulGen D.toPre.P.L _ _ _ _ ω (LB.pullGen D.toPre.P.L _ _ κ g.b.left))
      (mulGen_isGen _ _ _ _ _ _ _ hω (pullGen_isGen _ _ _ _ hκ.1 _))
    have vω' : ∀ z J, Good D.toPre.P.L z J → val ω (𝟙 _) z J * val κ g.b.left z J = val ω' (𝟙 _) z J := fun z J hJ => by
      rw [vω _ _ z J hJ, val_mul hJ, val_pull hJ, Category.id_comp]
    have c := (hP' t t' s s' hs hs' ht κ hκ g _ act ω ω' hω hω' vω').1 χ
    rw [eh, neg_eq_of_add_eq_zero_right hχ] at c
    have a := CoefBasic.isCoef_coef g hω χ' s' z J hJ
    have a' := CoefBasic.isCoef_coef _ hω' χ s z J hJ
    have m := TorusExt.charVal_add g hJ χ χ'
    have l : lift (𝟙 (TF (R := R) F)) (TorusExt.gtNeg g).b = lift (𝟙 _) g.b⁻¹ := by rw [b']
    rw [hχ, TorusExt.charVal_zero g hJ, _root_.one_mul] at m
    rw [c, a', l, ← vω' z J hJ, _root_.mul_assoc, _root_.mul_assoc, ← Units.val_mul, ← Units.val_mul] at a
    rw [(Units.eq_mul_inv_iff_mul_eq _).2 a.symm, _root_.mul_assoc, ← Units.val_mul, m]
    congr 2
    have v := congrArg Additive.ofMul (v' χ z J hJ)
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, TorusExt.charVal] at v ⊢
    linear_combination (norm := abel) v
  obtain ⟨bij, -⟩ := expBijF_and_expandsF_lin hL R I hA D A G hS U
  obtain ⟨ts, st⟩ := bij F N hN w₀ hw₀
  obtain ⟨σ, hσ⟩ := FamFree.exists_sec_ne_zero (D := D.toPre) (F := F) hL.2.1.secTwist hN (-p.y)
  obtain ⟨s, rfl, -⟩ := FamFree.exists_fam_single hG D.tau_bimult hN (-p.y) σ
  obtain ⟨x', hx⟩ := exists_sval_ne_zero _ hσ z hJ
  obtain ⟨x, rfl⟩ : ∃ x, x⁻¹ = x' := ⟨x'⁻¹, inv_inv _⟩
  obtain ⟨t, ht, -⟩ := st s
  obtain ⟨t₁, h₁⟩ := exists_twist A.A A.isLB (ψ := translT A.A θ.pt) (hm := lift_snd _ _) θ.isGen t
  obtain ⟨t₂, h₂⟩ := exists_twist A.A A.isLB (ψ := negT A.A _) (hm := lift_snd _ _) hα t₁
  obtain ⟨t₃, h₃⟩ := exists_twist A.A A.isLB (ψ := translT A.A θ.pt) (hm := lift_snd _ _) θ.isGen t₂
  obtain ⟨s₁, hs₁, -⟩ := ts t₁
  obtain ⟨s₂, hs₂, -⟩ := ts t₂
  obtain ⟨s₃, hs₃, -⟩ := ts t₃
  have e₁ := phi_at hG p w hw (hΦ _ _ _ _ ht hs₁ h₁) (-p.y) 0 (neg_add_cancel _) (x * p.g.b)⁻¹ z hJ
  have e₂ := neg _ _ _ _ hs₁ hs₂ h₂ 0 0 (add_zero _) (x * p.g.b)
  have e₃ := phi_at hG p w hw (hΦ _ _ _ _ hs₂ hs₃ h₃) 0 p.y (zero_add _) x z hJ
  have e₄ := neg _ _ _ _ ht hs₃ (isTwistPull_of_sym A.A A.isLB θ α hα hαs h₁ h₂ h₃) (-p.y) p.y (neg_add_cancel _) x
  have cn : cP D.toPre (TF (R := R) F) (-p.y) = (p.g.b ^ N)⁻¹ := by
    rw [← cPoint_y, eq_inv_iff_mul_eq_one, ← cPoint_add, neg_add_cancel, cPoint_zero]
  have m := TorusExt.charVal_add p.g hJ p.y (-p.y)
  rw [add_neg_cancel, TorusExt.charVal_zero p.g hJ, _root_.one_mul, cn, cPoint_y] at m
  have z₀ := TorusExt.charVal_zero p.g hJ
  have key := canon_identity hG N ν hν eB κ hκ p.g.b x z hJ
  have hu : IsUnit (sval (s.s (-p.y)) (lift (𝟙 (TF (R := R) F)) x⁻¹).left z J) := by
    obtain ⟨a, ha⟩ := CoefBasic.cstH_surj z (sval (s.s (-p.y)) (lift (𝟙 (TF (R := R) F)) x⁻¹).left z J)
    rw [← ha] at hx ⊢
    exact (IsUnit.mk0 a fun h => hx (by rw [h, map_zero])).map _
  rw [mul_inv x, inv_mul_cancel_right, ← mul_inv x, cn] at e₁
  rw [cPoint_zero, C.face, C.face] at e₂
  rw [cPoint_zero, C.face] at e₃
  rw [cn, cPoint_y, C.s01 _ (p.g.b ^ N), e₃, e₂, e₁, _root_.mul_assoc, _root_.mul_assoc, hu.mul_right_inj, ← Units.val_mul,
    ← Units.val_mul, Units.val_inj, ← key] at e₄
  have a₁ := congrArg Additive.ofMul e₄
  have a₂ := congrArg Additive.ofMul m
  have a₃ := congrArg Additive.ofMul z₀
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, ofMul_pow, ofMul_one, TorusExt.charVal] at a₁ a₂ a₃ ⊢
  linear_combination (norm := abel) a₁ + a₂ - a₃
end GlobalTheory.SymFrame
