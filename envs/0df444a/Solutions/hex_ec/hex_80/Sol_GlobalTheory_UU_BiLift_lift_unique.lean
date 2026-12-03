-- Prove2me | solution 1 for GlobalTheory.UU.BiLift.lift_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T07:06:52.838039+00:00
-- url     : https://prove2.me/submissions/e6297390-f64f-4c8b-af6a-76ccad0bacb9

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
import Definitions.hex_2c.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPullLam
import Definitions.hex_66.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqOneOfGroupLike
import Definitions.hex_34.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_BiTrivTransport
import Definitions.hex_06.hex_71.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CoeffMemOfPoints
import Definitions.hex_ea.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_BiTrivLiftOfIsNilpotent
import Theorems.hex_bc.hex_75.Thm_GlobalTheory_UU_BiLift_exists_red_lift
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_b1.hex_0b.Thm_GlobalTheory_UU_BiLift_exists_defect
import Theorems.hex_bf.hex_81.Thm_GlobalTheory_UU_BiLift_exists_pull_lam
import Theorems.hex_3a.hex_f9.Thm_GlobalTheory_UU_BiLift_formEq_refl
import Theorems.hex_cf.hex_56.Thm_GlobalTheory_UU_BiLift_prod_lam
import Theorems.hex_34.hex_a1.Thm_GlobalTheory_UU_BiLift_unit_eq_one
import Theorems.hex_94.hex_a9.Thm_GlobalTheory_UU_BiTransport_prod_lam
import Theorems.hex_f9.hex_68.Thm_GlobalTheory_UU_UnitRigid_unit_eq_one
import Theorems.hex_93.hex_1b.Thm_GlobalTheory_coe_unitsAddMonoidAlgebraEquiv
import Theorems.hex_7b.hex_50.Thm_GlobalTheory_mem_coactionWeightSpace
import Theorems.hex_7b.hex_27.Thm_GlobalTheory_trivialCoaction_apply
import Theorems.hex_bc.hex_c4.Thm_GlobalTheory_tupleCoface_last
import Theorems.hex_9d.hex_a0.Thm_GlobalTheory_tupleCoface_zero
import Theorems.hex_43.hex_26.Thm_GlobalTheory_tupleContraction_apply
import Theorems.hex_8d.hex_f4.Thm_P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0
import Theorems.hex_0d.hex_27.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_face__8d4277abb339
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.coe_unitsAddMonoidAlgebraEquiv
attribute [local simp] GlobalTheory.mem_coactionWeightSpace
attribute [local simp] GlobalTheory.trivialCoaction_apply
attribute [local simp] GlobalTheory.tupleCoface_last
attribute [local simp] GlobalTheory.tupleCoface_zero
attribute [local simp] GlobalTheory.tupleContraction_apply
attribute [local simp] P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0


section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
namespace GlobalTheory.UU.BiLift
variable {A : Type} [CommRing A] {J : Ideal A} {X : Type} [AddCommGroup X]
  {G : Over (Spec (CommRingCat.of A))} [GrpObj G] [IsCommMonObj G] {L : RigLB G}
set_option hygiene false in
local notation "𝕋" => splitTorus (Spec (CommRingCat.of A)) X
private theorem exists_unit_ratio_of_isGen (c : CubicalStr G L) {W : Over (Spec (CommRingCat.of A))} (a x : W ⟶ G)
    (σ₁ σ₂ : LB.Gen (LB.LinComb L.L (lam a x) Oε)) (h₁ : σ₁.IsGen) (h₂ : σ₂.IsGen) :
    ∃ f : Γ(W.left, ⊤)ˣ, ∀ (Z : Over (Spec (CommRingCat.of A))) (r : Z ⟶ W) (z : Z.left) (I), Good L.L z I →
      val σ₁ r.left z I = gm r.left z ⊤ f * val σ₂ r.left z I := by
  have hL : L.L.IsLB := L.3
  have hF : FormEq (Sum.elim (lam a x) (lam a x)) (Sum.elim Oε fun k => -Oε k) (lam (1 : W ⟶ G) x) Oε := by
    intro U _ h
    rw [Fintype.prod_sum_type, prod_lam (1 : W ⟶ G) x h]
    simp only [Sum.elim_inl, Sum.elim_inr, zpow_neg, Finset.prod_inv_distrib, _root_.mul_inv_cancel, _root_.one_mul]
    rw [mul_right_comm (h _) (h _)⁻¹ (h _)⁻¹, _root_.mul_inv_cancel, _root_.one_mul, _root_.inv_mul_cancel]
  obtain ⟨s₃, g₃, v₃⟩ := exists_gen hL hF (LB.mulGen L.L _ _ _ _ σ₂ (LB.invGen L.L _ _ σ₂))
    (ReciprocityTheory.ChartRestriction.G.DVR.mulGen_isGen L.L _ _ _ _ _ _ h₂ (ReciprocityTheory.ChartRestriction.G.DVR.invGen_isGen L.L _ _ _ h₂))
  obtain ⟨f, hf⟩ := exists_defect c a 1 x (φ₁ := lam a x) (φ₂ := lam a x) (φ₃ := lam 1 x)
    (by rw [_root_.mul_one]; exact formEq_refl _) (formEq_refl _) (formEq_refl _) σ₁ σ₂ s₃ h₁ h₂ g₃
  refine ⟨f, fun Z r z I hI => ?_⟩
  rw [hf Z r z I hI, v₃ _ _ z I hI, val_mul hI, val_inv, _root_.mul_inv_cancel, _root_.mul_one]
  have e1 : r ≫ (1 : W ⟶ G) = 1 := by simp
  rw [e1, (isCub_cubV c hI).face₂, _root_.one_mul]
private theorem eq_mul_of_four_factorizations {U : Type} [CommGroup U] {F Ft Ft' B Bt Bt' C At At' Aq : U}
    (hA : Aq = F * B) (hAt : At = Ft * Bt) (hAt' : At' = Ft' * Bt') (lA : Aq = C * At * At')
    (lB : B = C * Bt * Bt') : F = Ft * Ft' := by
  have e : F * B = (Ft * Ft') * B := by
    rw [← hA, lA, hAt, hAt', lB]
    ac_rfl
  exact mul_right_cancel e
variable (c : CubicalStr G L) (i : 𝕋 ⟶ G)
  (s₀ : LB.Gen (LB.LinComb L.L (fun k => pullback.fst (𝕋 ⊗ G).hom (red J) ≫ lamφ i k) Oε))
variable {c i s₀}
variable (h₀ : s₀.IsGen)
  (l₀ : ∀ (Z : Over (Spec (CommRingCat.of A))) (t t' : Z ⟶ 𝕋) (x : Z ⟶ G)
    (a b d : Z.left ⟶ pullback (𝕋 ⊗ G).hom (red J)), a ≫ pullback.fst _ _ = (lift (t * t') x).left →
    b ≫ pullback.fst _ _ = (lift t x).left → d ≫ pullback.fst _ _ = (lift t' x).left → ∀ (z : Z.left) (I),
    Good L.L z I → val s₀ a z I = cubV c z I (t ≫ i) (t' ≫ i) x * val s₀ b z I * val s₀ d z I)
end GlobalTheory.UU.BiLift
namespace GlobalTheory.UU
end GlobalTheory.UU
end
end

set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.BiLift
variable {A : Type} [CommRing A] {J : Ideal A} {X : Type} [AddCommGroup X]
  {G : Over (Spec (CommRingCat.of A))} [GrpObj G] [IsCommMonObj G] {L : RigLB G}
set_option hygiene false in
local notation "𝕋" => splitTorus (Spec (CommRingCat.of A)) X
variable (c : CubicalStr G L) (i : 𝕋 ⟶ G)
  (s₀ : LB.Gen (LB.LinComb L.L (fun k => pullback.fst (𝕋 ⊗ G).hom (red J) ≫ lamφ i k) Oε))
variable {c i s₀}
namespace GlobalTheory.UU.BiLift
theorem _root_.solution (hJ : IsNilpotent J) {Y Y' : Over (Spec (CommRingCat.of A))} {x : Y ⟶ G} {x' : Y' ⟶ G} {s s'}
    (hs : s.IsGen) (hs' : s'.IsGen) (r : Reduces i s₀ x s) (r' : Reduces i s₀ x' s') (l : LawOne c i x s)
    (l' : LawOne c i x' s') {Z : Over (Spec (CommRingCat.of A))} (t : Z ⟶ 𝕋) (y : Z ⟶ Y) (y' : Z ⟶ Y')
    (h : y ≫ x = y' ≫ x') (z : Z.left) (I) (hI : Good L.L z I) :
    val s (lift t y).left z I = val s' (lift t y').left z I := by
  have hL : L.L.IsLB := L.3
  let P := pullback x x'
  let p₁ : P ⟶ Y := pullback.fst x x'
  let p₂ : P ⟶ Y' := pullback.snd x x'
  have hp : p₁ ≫ x = p₂ ≫ x' := pullback.condition
  obtain ⟨σ₁, g₁, v₁⟩ := exists_pull_lam (lift (fst 𝕋 P) (snd 𝕋 P ≫ p₁)) (a' := fst 𝕋 P ≫ i)
    (x' := snd 𝕋 P ≫ (p₁ ≫ x)) (by simp) (by simp) s hs
  obtain ⟨σ₂, g₂, v₂⟩ := exists_pull_lam (lift (fst 𝕋 P) (snd 𝕋 P ≫ p₂)) (a' := fst 𝕋 P ≫ i)
    (x' := snd 𝕋 P ≫ (p₁ ≫ x)) (by simp) (by simp [hp]) s' hs'
  have c₁ : ∀ {Z₁ : Over (Spec (CommRingCat.of A))} (u : Z₁ ⟶ 𝕋) (q : Z₁ ⟶ P),
      (lift u q).left ≫ (lift (fst 𝕋 P) (snd 𝕋 P ≫ p₁)).left = (lift u (q ≫ p₁)).left := by
    intro Z₁ u q; rw [← Over.comp_left, comp_lift, lift_fst, lift_snd_assoc]
  have c₂ : ∀ {Z₁ : Over (Spec (CommRingCat.of A))} (u : Z₁ ⟶ 𝕋) (q : Z₁ ⟶ P),
      (lift u q).left ≫ (lift (fst 𝕋 P) (snd 𝕋 P ≫ p₂)).left = (lift u (q ≫ p₂)).left := by
    intro Z₁ u q; rw [← Over.comp_left, comp_lift, lift_fst, lift_snd_assoc]
  obtain ⟨f, hf⟩ := exists_unit_ratio_of_isGen c (fst 𝕋 P ≫ i) (snd 𝕋 P ≫ (p₁ ≫ x)) σ₁ σ₂ g₁ g₂
  have key : ∀ {Z₁ : Over (Spec (CommRingCat.of A))} (u : Z₁ ⟶ 𝕋) (q : Z₁ ⟶ P) (z : Z₁.left) (I) (hI : Good L.L z I),
      val s (lift u (q ≫ p₁)).left z I = gm (lift u q).left z ⊤ f * val s' (lift u (q ≫ p₂)).left z I := by
    intro Z₁ u q z I hI
    rw [← c₁, ← v₁ _ _ z I hI, ← c₂, ← v₂ _ _ z I hI]
    exact hf Z₁ (lift u q) z I hI
  have hq : ∀ {Z₁ : Over (Spec (CommRingCat.of A))} (q : Z₁ ⟶ P), (q ≫ p₂) ≫ x' = (q ≫ p₁) ≫ x := by
    intro Z₁ q; rw [Category.assoc, Category.assoc, hp]
  have f1 : f = 1 := by
    refine UnitRigid.unit_eq_one A J hJ X P f ?_ ?_
    · intro Z₁ u u' q z
      obtain ⟨I, hI⟩ := exists_good_pt hL z
      refine eq_mul_of_four_factorizations (key (u * u') q z I hI) (key u q z I hI) (key u' q z I hI) (l Z₁ u u' (q ≫ p₁) z I hI) ?_
      rw [l' Z₁ u u' (q ≫ p₂) z I hI, hq]
    · intro Z₁ hZ u q z
      obtain ⟨I, hI⟩ := exists_good_pt hL z
      obtain ⟨a, ha⟩ := exists_red_lift hZ (lift u ((q ≫ p₁) ≫ x))
      have e1 := r Z₁ u (q ≫ p₁) a ha z I hI
      have e2 := r' Z₁ u (q ≫ p₂) a (by rw [ha, hq]) z I hI
      have e3 := key u q z I hI
      rw [e1, e2] at e3
      exact (mul_eq_right.mp e3.symm)
  have e := key t (pullback.lift y y' h) z I hI
  rw [pullback.lift_fst, pullback.lift_snd, f1, map_one, _root_.one_mul] at e
  exact e
end GlobalTheory.UU.BiLift
