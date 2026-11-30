-- Prove2me | solution 1 for GlobalTheory.GroupGlue.exists_grpObj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:37:15.481351+00:00
-- url     : https://prove2.me/submissions/b2a0673d-d97e-4564-8c7d-65cb2224e9c0

import Mathlib
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_e1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSemiAbelianOfCharts
import Theorems.hex_11.hex_8c.Thm_GlobalTheory_GroupGlue_exists_endo
import Theorems.hex_6e.hex_e7.Thm_GlobalTheory_GroupGlue_MulCompat_one
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_6f.hex_34.Thm_GlobalTheory_GroupGlue_exists_mul
import Theorems.hex_75.hex_f4.Thm_GlobalTheory_GroupGlue_exists_one
import Theorems.hex_3f.hex_fd.Thm_GlobalTheory_GroupGlue_over_ext
import Theorems.hex_91.hex_1f.Thm_GlobalTheory_GroupGlue_exists_rep
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.GroupGlue
variable {X : Scheme.{0}} (𝒰 : X.OpenCover.{0})
variable {𝒰} {G : Over X} {H : ∀ i, Over (𝒰.X i)} {ψ : ∀ i, (H i).left ⟶ G.left}
variable [∀ i, GrpObj (H i)]
namespace GlobalTheory.GroupGlue
theorem _root_.solution (hm : MulCompat ψ) (hψ : ∀ i, IsPullback (ψ i) (H i).hom G.hom (𝒰.f i)) :
    ∃ _ : GrpObj G, ∀ i, IsGrpPullback (H i) G (𝒰.f i) (ψ i) := by
  obtain ⟨m, hM⟩ := exists_mul hm hψ
  obtain ⟨e, hE⟩ := exists_one hm hψ
  obtain ⟨v, hv⟩ := exists_endo hψ (fun i => ι[H i]) (fun i j S u w a b hab => by
    rw [← Hom.inv_def, ← Hom.inv_def]
    exact MulCompat.inv hm hψ a b hab)
  have hv' : ∀ i, (ι[H i]).left ≫ ψ i = ψ i ≫ v.left := hv
  have hI : ∀ (T : Over X) (x : T ⟶ G) (i : 𝒰.I₀) (S : Scheme.{0}) (u : S ⟶ 𝒰.X i) (g : S ⟶ T.left)
      (a : Over.mk u ⟶ H i), a.left ≫ ψ i = g ≫ x.left → (a⁻¹).left ≫ ψ i = g ≫ (x ≫ v).left := by
    intro T x i S u g a ha
    rw [Hom.inv_def, Over.comp_left, Category.assoc, hv', ← Category.assoc, ha]
    simp
  have LA : ∀ (T : Over X) (x y w : T ⟶ G), lift (lift x y ≫ m) w ≫ m = lift x (lift y w ≫ m) ≫ m := by
    intro T x y w
    refine over_ext (𝒰 := 𝒰) fun i S g u hu => ?_
    obtain ⟨a, ha⟩ := exists_rep hψ hu x
    obtain ⟨b, hb⟩ := exists_rep hψ hu y
    obtain ⟨c, hc⟩ := exists_rep hψ hu w
    rw [← hM i S u _ _ T _ _ g (hM i S u a b T x y g ha hb) hc,
      ← hM i S u _ _ T _ _ g ha (hM i S u b c T y w g hb hc), _root_.mul_assoc]
  have L1 : ∀ (T : Over X) (t : T ⟶ 𝟙_ (Over X)) (x : T ⟶ G), lift (t ≫ e) x ≫ m = x := by
    intro T t x
    obtain rfl : t = toUnit T := toUnit_unique _ _
    refine over_ext (𝒰 := 𝒰) fun i S g u hu => ?_
    obtain ⟨a, ha⟩ := exists_rep hψ hu x
    rw [← hM i S u _ _ T _ _ g (hE i S u T g hu) ha, _root_.one_mul, ha]
  have L2 : ∀ (T : Over X) (t : T ⟶ 𝟙_ (Over X)) (x : T ⟶ G), lift x (t ≫ e) ≫ m = x := by
    intro T t x
    obtain rfl : t = toUnit T := toUnit_unique _ _
    refine over_ext (𝒰 := 𝒰) fun i S g u hu => ?_
    obtain ⟨a, ha⟩ := exists_rep hψ hu x
    rw [← hM i S u _ _ T _ _ g ha (hE i S u T g hu), _root_.mul_one, ha]
  have L3 : ∀ (T : Over X) (x : T ⟶ G), lift (x ≫ v) x ≫ m = toUnit T ≫ e := by
    intro T x
    refine over_ext (𝒰 := 𝒰) fun i S g u hu => ?_
    obtain ⟨a, ha⟩ := exists_rep hψ hu x
    rw [← hM i S u _ _ T _ _ g (hI T x i S u g a ha) ha, _root_.inv_mul_cancel, hE i S u T g hu]
  have L4 : ∀ (T : Over X) (x : T ⟶ G), lift x (x ≫ v) ≫ m = toUnit T ≫ e := by
    intro T x
    refine over_ext (𝒰 := 𝒰) fun i S g u hu => ?_
    obtain ⟨a, ha⟩ := exists_rep hψ hu x
    rw [← hM i S u _ _ T _ _ g ha (hI T x i S u g a ha), _root_.mul_inv_cancel, hE i S u T g hu]
  refine ⟨{ one := e, mul := m, inv := v, one_mul := ?_, mul_one := ?_, mul_assoc := ?_, left_inv := ?_, right_inv := ?_ }, fun i => ⟨hψ i, fun T' x y x₀ y₀ hx hy => ?_⟩⟩
  · rw [leftUnitor_hom]
    convert L1 _ (fst _ _) (snd _ _) using 2
    apply CartesianMonoidalCategory.hom_ext <;> simp
  · rw [rightUnitor_hom]
    convert L2 _ (snd _ _) (fst _ _) using 2
    apply CartesianMonoidalCategory.hom_ext <;> simp
  · rw [← Category.assoc]
    convert LA _ (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _) (snd _ _) using 2 <;>
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;> simp
  · have e1 := L3 G (𝟙 G)
    rwa [Category.id_comp] at e1
  · have e1 := L4 G (𝟙 G)
    rwa [Category.id_comp] at e1
  · show (lift x₀ y₀ ≫ m).left = (x * y).left ≫ ψ i
    let k : Over.mk T'.hom ⟶ T' := Over.homMk (𝟙 _) (by simp)
    have e1 := hM i T'.left T'.hom (k ≫ x) (k ≫ y) _ x₀ y₀ (𝟙 _) (by simp [k, hx]) (by simp [k, hy])
    rw [← MonObj.comp_mul] at e1
    simpa [k] using e1.symm
end GlobalTheory.GroupGlue
