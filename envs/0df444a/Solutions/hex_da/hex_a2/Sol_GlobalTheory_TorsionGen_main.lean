-- Prove2me | solution 1 for GlobalTheory.TorsionGen.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:41:48.661376+00:00
-- url     : https://prove2.me/submissions/0bbd6bbe-4634-46d1-b10f-bec5b010b0ca

import Mathlib
import Definitions.hex_0c.hex_c7.Def_ReciprocityTheory_DualLattices_TowerZeroSurjective
import Definitions.hex_f4.hex_79.Def_ReciprocityTheory_DualLattices_LinPairStatement
import Definitions.hex_59.hex_e7.Def_ReciprocityTheory_DualLattices_SubMemOfCompat
import Definitions.hex_ac.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_LePreimageOfNil
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_11.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_GenericFiberCubeInclusion
import Definitions.hex_77.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_AlWellDefSt
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_cd.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ProdCocycleMul
import Theorems.hex_5f.hex_9a.Thm_GlobalTheory_TorsionGen_ratio_translate
import Theorems.hex_4b.hex_61.Thm_P2M_GlobalTheory_TorsionGen_comp_pow__354f5e2a93be
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_TorsionGen_spread
import Theorems.hex_bc.hex_d8.Thm_GlobalTheory_TorsionGen_exists_sigma

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct IsLocalRing Matrix CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Be2 ReciprocityTheory.ChartRestriction.G.Chart
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.TorsionGen
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {P : LB (G ⊗ G).left} (β : IsBiext G P)
namespace GlobalTheory.TorsionGen
theorem _root_.solution :
  (∀ (S : Scheme.{0}) (G : Over S) [GrpObj G] [IsCommMonObj G] (P : ReciprocityTheory.ChartRestriction.G.Semi.LB (G ⊗ G).left) (β : ReciprocityTheory.ChartRestriction.G.Semi.IsBiext G P) (T : Over S) (z : T.left)
    (J : (T.left ⟶ (G ⊗ G).left) → P.1), ReciprocityTheory.ChartRestriction.G.Geo.Tor.Good P z J → ∀ t₁ t₂ : (T ⟶ G) → (T ⟶ G) → (T ⟶ G) → (T.left.presheaf.stalk z)ˣ,
    (∀ x x' y, t₁ x x' y = ReciprocityTheory.ChartRestriction.G.Geo.Tor.val β.law1 (lift x (lift x' y)).left z J) → (∀ x y y', t₂ x y y' = ReciprocityTheory.ChartRestriction.G.Geo.Tor.val β.law2 (lift x (lift y y')).left z J) →
    (∀ x x' x'' y, t₁ (x * x') x'' y * t₁ x x' y = t₁ x (x' * x'') y * t₁ x' x'' y) ∧ (∀ x x' y, t₁ x x' y = t₁ x' x y) ∧
    (∀ x y y' y'', t₂ x (y * y') y'' * t₂ x y y' = t₂ x y (y' * y'') * t₂ x y' y'') ∧ (∀ x y y', t₂ x y y' = t₂ x y' y) ∧
    (∀ x x' y y', t₁ x x' (y * y') * t₂ x y y' * t₂ x' y y' = t₂ (x * x') y y' * t₁ x x' y * t₁ x x' y')) →
  (∀ (S : Scheme.{0}) (G : Over S) [GrpObj G] [IsCommMonObj G] (K : Type) [Field K] [IsAlgClosed K] (f : Spec (CommRingCat.of K) ⟶ S) (N : ℕ) (P : ReciprocityTheory.ChartRestriction.G.Semi.LB (G ⊗ G).left) (β : ReciprocityTheory.ChartRestriction.G.Semi.IsBiext G P) (x : Over.mk f ⟶ G), x ^ N = 1 →
    ∃ σ : ReciprocityTheory.ChartRestriction.G.Semi.LB.Gen (ReciprocityTheory.ChartRestriction.G.Semi.LB.LinComb P (K := PUnit) (fun _ => (((𝟙 G) ^ N : G ⟶ G) ▷ Over.mk f).left ≫ (lift (snd G (Over.mk f) ≫ x) (fst G (Over.mk f))).left) (fun _ => 1)), σ.IsGen ∧
      ∀ y : Over.mk f ⟶ G, y ^ N = 1 → (∀ (z : (Over.mk f).left) (J : ((Over.mk f).left ⟶ (G ⊗ G).left) → P.1), ReciprocityTheory.ChartRestriction.G.Geo.Tor.Good P z J →
        ∏ k ∈ Finset.range N, ReciprocityTheory.ChartRestriction.G.Geo.Tor.val β.law1 (lift (x ^ k) (lift x y)).left z J = ∏ k ∈ Finset.range N, ReciprocityTheory.ChartRestriction.G.Geo.Tor.val β.law2 (lift x (lift (y ^ k) y)).left z J) →
      ∀ (Z : Scheme.{0}) (r : Z ⟶ (G ⊗ Over.mk f).left) (z : Z) (J : (Z ⟶ (G ⊗ G).left) → P.1), ReciprocityTheory.ChartRestriction.G.Geo.Tor.Good P z J →
        ReciprocityTheory.ChartRestriction.G.Geo.Tor.val σ (r ≫ (lift (fst G (Over.mk f) * (snd G (Over.mk f) ≫ y)) (snd G (Over.mk f))).left) z J = ReciprocityTheory.ChartRestriction.G.Geo.Tor.val σ r z J) := by
  intro H S G _ _ K _ _ f N P β x hx
  obtain ⟨σ, hσ, hv⟩ := exists_sigma β (snd G (Over.mk f) ≫ x) (fst G (Over.mk f)) N
    (by rw [← comp_pow', hx, MonObj.comp_one])
    ((((𝟙 G) ^ N : G ⟶ G) ▷ Over.mk f).left ≫ (lift (snd G (Over.mk f) ≫ x) (fst G (Over.mk f))).left) (by
      rw [← Over.comp_left, comp_lift, whiskerRight_fst, whiskerRight_snd_assoc, comp_pow', Category.comp_id])
  refine ⟨σ, hσ, fun y hy h Z r z J hJ => ?_⟩
  let T' : Over S := Over.mk (r ≫ (G ⊗ Over.mk f).hom)
  let ρ : T' ⟶ G ⊗ Over.mk f := Over.homMk r rfl
  have e₁ := hv T' (ρ ≫ lift (fst G (Over.mk f) * (snd G (Over.mk f) ≫ y)) (snd G (Over.mk f))) z J hJ
  have e₂ := hv T' ρ z J hJ
  have a₁ : (ρ ≫ lift (fst G (Over.mk f) * (snd G (Over.mk f) ≫ y)) (snd G (Over.mk f))) ≫ snd G (Over.mk f) ≫ x =
      (ρ ≫ snd G (Over.mk f)) ≫ x := by simp
  have a₂ : (ρ ≫ lift (fst G (Over.mk f) * (snd G (Over.mk f) ≫ y)) (snd G (Over.mk f))) ≫ fst G (Over.mk f) =
      (ρ ≫ fst G (Over.mk f)) * ((ρ ≫ snd G (Over.mk f)) ≫ y) := by
    rw [Category.assoc, lift_fst, MonObj.comp_mul, Category.assoc]
  rw [a₁, a₂] at e₁
  rw [← Category.assoc] at e₂
  obtain ⟨-, -, c₃, c₄, c₅⟩ := H S G P β T' z J hJ (fun a b c => val β.law1 (lift a (lift b c)).left z J)
    (fun a b c => val β.law2 (lift a (lift b c)).left z J) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  refine e₁.trans (Eq.trans (congrArg (· * _) ?_) e₂.symm)
  exact ratio_translate (fun a b c : T' ⟶ G => val β.law1 (lift a (lift b c)).left z J)
    (fun a b c : T' ⟶ G => val β.law2 (lift a (lift b c)).left z J) c₃ c₄ c₅ ((ρ ≫ snd G (Over.mk f)) ≫ x)
    (ρ ≫ fst G (Over.mk f)) ((ρ ≫ snd G (Over.mk f)) ≫ y) N
    ((comp_pow' _ x N).symm.trans ((congrArg _ hx).trans (MonObj.comp_one _)))
    ((comp_pow' _ y N).symm.trans ((congrArg _ hy).trans (MonObj.comp_one _))) (spread β x y N hx hy h T' (ρ ≫ snd G (Over.mk f)) z J hJ)
end GlobalTheory.TorsionGen
