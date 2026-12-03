-- Prove2me | solution 1 for GlobalTheory.UU.BiLift.exists_lift_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:05:19.226156+00:00
-- url     : https://prove2.me/submissions/b2e698eb-7d15-4683-9a9e-ca496a91e199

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
import Theorems.hex_90.hex_24.Thm_GlobalTheory_UU_BiLift_exists_reduces
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_82.hex_2d.Thm_GlobalTheory_UU_UnitCob_exists_coboundary
import Theorems.hex_67.hex_a3.Thm_P2M_GlobalTheory_UU_BiLift_exists_defect__90f18aed83a4
import Theorems.hex_7f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_DVR_scaleGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
variable (c : CubicalStr G L) (i : 𝕋 ⟶ G)
  (s₀ : LB.Gen (LB.LinComb L.L (fun k => pullback.fst (𝕋 ⊗ G).hom (red J) ≫ lamφ i k) Oε))
variable {c i s₀}
variable (h₀ : s₀.IsGen)
  (l₀ : ∀ (Z : Over (Spec (CommRingCat.of A))) (t t' : Z ⟶ 𝕋) (x : Z ⟶ G)
    (a b d : Z.left ⟶ pullback (𝕋 ⊗ G).hom (red J)), a ≫ pullback.fst _ _ = (lift (t * t') x).left →
    b ≫ pullback.fst _ _ = (lift t x).left → d ≫ pullback.fst _ _ = (lift t' x).left → ∀ (z : Z.left) (I),
    Good L.L z I → val s₀ a z I = cubV c z I (t ≫ i) (t' ≫ i) x * val s₀ b z I * val s₀ d z I)
private theorem mul_eq_mul_of_cocycle_relations {U : Type} [CommGroup U] {W F1 F2 F3 F4 T1 T2 T3 T4 V1 V2 V3 chamberPairTwoThree chamberPairThreeFour : U}
    (E1 : W = F1 * (T1 * chamberPairTwoThree * V3)) (E2 : chamberPairTwoThree = F2 * (T2 * V1 * V2)) (E3 : W = F3 * (T3 * V1 * chamberPairThreeFour))
    (E4 : chamberPairThreeFour = F4 * (T4 * V2 * V3)) (hc : T1 * T2 = T3 * T4) : F1 * F2 = F3 * F4 := by
  have h1 : (F1 * F2) * ((T1 * T2) * (V1 * V2 * V3)) = W := by rw [E1, E2]; ac_rfl
  have h2 : (F3 * F4) * ((T3 * T4) * (V1 * V2 * V3)) = W := by rw [E3, E4]; ac_rfl
  rw [hc] at h1
  exact mul_right_cancel (h1.trans h2.symm)
private theorem mul_assoc_comm_law {U : Type} [CommGroup U] {Gq F θ Vt Vt' Gt Gt' : U} (h : F * Gq = Gt * Gt') :
    Gq * (F * (θ * Vt * Vt')) = θ * (Gt * Vt) * (Gt' * Vt') := by
  have e : Gq * (F * (θ * Vt * Vt')) = (F * Gq) * (θ * Vt * Vt') := by ac_rfl
  rw [e, h]
  ac_rfl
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
variable (h₀ : s₀.IsGen)
  (l₀ : ∀ (Z : Over (Spec (CommRingCat.of A))) (t t' : Z ⟶ 𝕋) (x : Z ⟶ G)
    (a b d : Z.left ⟶ pullback (𝕋 ⊗ G).hom (red J)), a ≫ pullback.fst _ _ = (lift (t * t') x).left →
    b ≫ pullback.fst _ _ = (lift t x).left → d ≫ pullback.fst _ _ = (lift t' x).left → ∀ (z : Z.left) (I),
    Good L.L z I → val s₀ a z I = cubV c z I (t ≫ i) (t' ≫ i) x * val s₀ b z I * val s₀ d z I)
include h₀ l₀
namespace GlobalTheory.UU.BiLift
theorem _root_.solution [IsMonHom i] (hJ : IsNilpotent J) {Y : Over (Spec (CommRingCat.of A))} [IsAffine Y.left]
    (x : Y ⟶ G) : ∃ s, s.IsGen ∧ Reduces i s₀ x s ∧ LawOne c i x s := by
  have hL : L.L.IsLB := L.3
  obtain ⟨s, hs, hr⟩ := exists_reduces h₀ hJ x
  obtain ⟨f, hf⟩ := exists_defect₁ c s hs
  have hmi : ∀ {Z : Over (Spec (CommRingCat.of A))} (u v : Z ⟶ 𝕋), (u * v) ≫ i = (u ≫ i) * (v ≫ i) := by
    intro Z u v
    exact MonObj.mul_comp u v i
  have hcoc : ∀ (Z : Over (Spec (CommRingCat.of A))) (t t' t'' : Z ⟶ 𝕋) (y : Z ⟶ Y) (z : Z.left),
      gm (lift (t * t') (lift t'' y)).left z ⊤ f * gm (lift t (lift t' y)).left z ⊤ f =
        gm (lift t (lift (t' * t'') y)).left z ⊤ f * gm (lift t' (lift t'' y)).left z ⊤ f := by
    intro Z t t' t'' y z
    obtain ⟨I, hI⟩ := exists_good_pt hL z
    have E1 := hf Z (t * t') t'' y z I hI
    have E2 := hf Z t t' y z I hI
    have E3 := hf Z t (t' * t'') y z I hI
    have E4 := hf Z t' t'' y z I hI
    rw [mul_assoc t t' t'', hmi] at E1
    rw [hmi] at E3
    exact mul_eq_mul_of_cocycle_relations E1 E2 E3 E4 ((isCub_cubV c hI).coc (t ≫ i) (t' ≫ i) (t'' ≫ i) (y ≫ x))
  have hred : ∀ (Z : Over (Spec (CommRingCat.of A))), (∃ s, s ≫ red J = Z.hom) →
      ∀ (t t' : Z ⟶ 𝕋) (y : Z ⟶ Y) (z : Z.left), gm (lift t (lift t' y)).left z ⊤ f = 1 := by
    intro Z hZ t t' y z
    obtain ⟨I, hI⟩ := exists_good_pt hL z
    obtain ⟨a, ha⟩ := exists_red_lift hZ (lift (t * t') (y ≫ x))
    obtain ⟨b, hb⟩ := exists_red_lift hZ (lift t (y ≫ x))
    obtain ⟨d, hd⟩ := exists_red_lift hZ (lift t' (y ≫ x))
    have E := hf Z t t' y z I hI
    rw [hr Z (t * t') y a ha z I hI, hr Z t y b hb z I hI, hr Z t' y d hd z I hI,
      l₀ Z t t' (y ≫ x) a b d ha hb hd z I hI] at E
    exact mul_eq_right.mp E.symm
  obtain ⟨g, hg1, hg2⟩ := UnitCob.exists_coboundary A J hJ X Y f hcoc hred
  refine ⟨scaleGen g s, scaleGen_isGen g hs, ?_, ?_⟩
  · intro Z t y a ha z I hI
    have hZ : ∃ s, s ≫ red J = Z.hom :=
      ⟨a ≫ pullback.snd _ _, by rw [Category.assoc, ← pullback.condition, ← Category.assoc, ha, Over.w]⟩
    rw [val_scaleGen g s _ hI, hr Z t y a ha z I hI, hg2 Z hZ t y z, _root_.one_mul]
  · intro Z t t' y z I hI
    rw [val_scaleGen g s _ hI, val_scaleGen g s _ hI, val_scaleGen g s _ hI, hf Z t t' y z I hI]
    exact mul_assoc_comm_law (hg1 Z t t' y z)
end GlobalTheory.UU.BiLift
