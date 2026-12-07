-- Prove2me | solution 1 for WeilConjectures.Etale.lerayTwoStepTopRead_deg
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T00:29:13.167329+00:00
-- url     : https://prove2.me/submissions/36447769-bf9a-4cd2-aa82-424c23af6af3

import Mathlib
import Definitions.hex_6e.hex_94.Def_WeilConjectures_Etale_LerayTwoStepTopReadDegDefs
import Theorems.hex_5b.hex_b8.Thm_WeilConjectures_Etale_lerayShriekTopReadNatIso_truncation_shift
import Theorems.hex_f6.hex_58.Thm_WeilConjectures_Etale_lerayTwoStepTopRead_kappa
import Theorems.hex_6d.hex_49.Thm_WeilConjectures_Etale_lerayTwoStepTopRead_shift

attribute [local instance] WeilConjectures.Etale.trstShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayTwoStepTopRead_deg`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.TraceFormula.Additivity (pullPlus LocallyProjective)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusSingleNatIso lerayShriekAb lerayShriekTopReadNatIso LerayLevelDiagram lerayProjectiveEdgeNatIso)
open private WeilConjectures.PoincareDuality.TraceFK.singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat

local notation "sH" => WeilConjectures.PoincareDuality.TraceFK.singleHomology
local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private theorem trst_core {C : Type*} [Category C] {X0 X0p X1 X1p M V V2 V3 T Tp Y : C}
    {Hκ : X0 ⟶ X1} {eN : X1 ⟶ M} {FN : M ⟶ Y} {e0 : X0 ⟶ X0p} {Hκp : X0p ⟶ X1p} {sRp : X1p ⟶ V}
    {Hε : V ⟶ V2} {Hεi : V2 ⟶ V3} {e3 : V3 ⟶ T} {E0 : T ⟶ Tp} {F0 : Tp ⟶ Y} {sR : X1 ⟶ V}
    {e2 : V ⟶ T} {ep : X1 ⟶ X1p}
    (hz : eN ≫ FN = sR ≫ e2 ≫ E0 ≫ F0) (hκ : e0 ≫ Hκp = Hκ ≫ ep) (hs : ep ≫ sRp = sR)
    (hε : Hε ≫ Hεi ≫ e3 = e2) :
    Hκ ≫ eN ≫ FN = e0 ≫ (Hκp ≫ sRp ≫ Hε) ≫ Hεi ≫ e3 ≫ E0 ≫ F0 := by
  rw [hz]; simp only [Category.assoc]
  rw [reassoc_of% hκ, reassoc_of% hs, reassoc_of% hε]

private theorem trst_shift {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [HasDerivedCategory 𝒜] (k1 k2 : ℤ)
    (hk : k1 = k2) {U V : DerivedCategory.Plus 𝒜} (g : U ⟶ V)
    (e0 : (Hp 𝒜 k2).obj U ⟶ (Hp 𝒜 k1).obj U) (he0 : e0 = eqToHom (by rw [hk])) :
    e0 ≫ (Hp 𝒜 k1).map g = (Hp 𝒜 k2).map g ≫ eqToHom (by rw [hk]) := by
  subst hk; subst he0; simp

private theorem trst_id {C : Type*} [Category C] {X Z : C} (e : X ⟶ X) (he : e = 𝟙 X) (f : X ⟶ Z) :
    e ≫ f = f := by
  subst he; simp

private theorem trst_eps {𝒳 𝒴 ℬ : Type*} [Category* 𝒳] [Category* 𝒴] [Category* ℬ] [Abelian ℬ]
    [HasDerivedCategory ℬ] (m : ℤ) {F₁ F₂ : 𝒳 ⥤ 𝒴} (ε : F₁ ≅ F₂) (W : 𝒳)
    (R : 𝒴 ⥤ DerivedCategory.Plus ℬ) {T : ℬ} {h3 : (Hp ℬ m).obj (R.obj (F₁.obj W)) = T}
    {h2 : (Hp ℬ m).obj (R.obj (F₁.obj W)) = T} {e3 : (Hp ℬ m).obj (R.obj (F₁.obj W)) ⟶ T}
    {e2 : (Hp ℬ m).obj (R.obj (F₁.obj W)) ⟶ T} (he3 : e3 = eqToHom h3) (he2 : e2 = eqToHom h2) :
    (Hp ℬ m).map (R.map (ε.hom.app W)) ≫ (Hp ℬ m).map (R.map (ε.inv.app W)) ≫ e3 = e2 := by
  subst he3; subst he2
  rw [← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, Iso.hom_inv_id_app]
  simp

set_option backward.isDefEq.respectTransparency.types false in

/-- Two-step reading of the top degree for an input concentrated in degrees $\le n$ -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] {X Y S P Q M : Scheme.{0}}
    (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [IsLocallyNoetherian S] [IsLocallyNoetherian Y]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) (d n ℓ : ℕ)
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ d)
    (hdj : ∀ s : S, topologicalKrullDim ↥((j ≫ p).base ⁻¹' {s}) ≤ d)
    (he : ∀ y : Y, topologicalKrullDim ↥((i ≫ r).base ⁻¹' {y}) ≤ (0 : ℕ))
    (hY : IsUnit (ℓ : Γ(Y, ⊤))) (hS : IsUnit (ℓ : Γ(S, ⊤))) {D : Type*} [Category* D]
    (L : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hL : LerayLevelDiagram L)
    (hG : ∀ a : ℤ, LerayLevelDiagram ((L ⋙ Hp _ (n : ℤ)) ⋙ Sp _ a))
    (hB : ∀ (a : ℕ) (x : D), ((lerayShriekAb i r).obj (((L ⋙ Hp _ (n : ℤ)) ⋙ Sp _ (a : ℤ)).obj x)).IsLE (a : ℤ))
    [∀ x, (L.obj x).IsLE (n : ℤ)] [∀ x, ((L ⋙ pullPlus (shriek i)).obj x).IsLE (n : ℤ)]
    [∀ x, ((L ⋙ pullPlus (shriek j)).obj x).IsLE (n : ℤ)]
    [∀ x, ((lerayShriekAb i r).obj (L.obj x)).IsLE ((n + 2 * 0 : ℕ) : ℤ)]
    [∀ x, (((L ⋙ Hp _ (n : ℤ)) ⋙ Sp _ (n : ℤ)).obj x).IsLE (n : ℤ)]
    [∀ x, ((((L ⋙ Hp _ (n : ℤ)) ⋙ Sp _ (n : ℤ)) ⋙ pullPlus (shriek i)).obj x).IsLE (n : ℤ)]
    [∀ x, (((L ⋙ Hp _ (n : ℤ)) ⋙ Sp _ ((0 : ℕ) : ℤ)).obj x).IsLE ((0 : ℕ) : ℤ)]
    [∀ x, ((((L ⋙ Hp _ (n : ℤ)) ⋙ Sp _ ((0 : ℕ) : ℤ)) ⋙ pullPlus (shriek i)).obj x).IsLE ((0 : ℕ) : ℤ)]
    [∀ x, ((lerayShriekAb i r).obj (((L ⋙ Hp _ (n : ℤ)) ⋙ Sp _ ((0 : ℕ) : ℤ)).obj x)).IsLE ((2 * 0 : ℕ) : ℤ)]
    (t₁ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj (L.obj x)) = 0)
    (t₂ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj ((lerayShriekAb i r).obj (L.obj x))) = 0)
    (t₃ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj (((L ⋙ Hp _ (n : ℤ)) ⋙ Sp _ (n : ℤ)).obj x)) = 0)
    (t₄ : ∀ (x : D) (a : ℤ), ∃ N : ℕ,
      (ℓ ^ N) • 𝟙 ((Hp _ a).obj ((lerayShriekAb i r).obj (((L ⋙ Hp _ (n : ℤ)) ⋙ Sp _ (n : ℤ)).obj x))) = 0)
    (t₅ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj (((L ⋙ Hp _ (n : ℤ)) ⋙ Sp _ ((0 : ℕ) : ℤ)).obj x)) = 0)
    (t₆ : ∀ (x : D) (a : ℤ), ∃ N : ℕ,
      (ℓ ^ N) • 𝟙 ((Hp _ a).obj ((lerayShriekAb i r).obj (((L ⋙ Hp _ (n : ℤ)) ⋙ Sp _ ((0 : ℕ) : ℤ)).obj x))) = 0)
    (x : D) :
    (lerayProjectiveEdgeNatIso w j p k q i r hp hq hr h d (n + 2 * 0) ℓ hd hS L hL t₂).hom.app x ≫
        (shriek k ⋙ Sp _ 0 ⋙ derivedPush q ⋙ Hp _ (2 * (d : ℤ))).map
          (eqToHom (by push_cast; rfl) ≫ (lerayShriekTopReadNatIso i r hr 0 ℓ he hY L n t₁).hom.app x) =
      eqToHom (by simp) ≫ (lerayShriekTopReadNatIso j p hp d ℓ hdj hS L n t₁).hom.app x ≫
        (Hp _ (2 * (d : ℤ))).map ((derivedPush p).map
          ((exactPlusSingleNatIso (shriek j) 0).inv.app ((Hp _ (n : ℤ)).obj (L.obj x)))) ≫
        eqToHom (by simp; rfl) ≫
        (lerayProjectiveEdgeNatIso w j p k q i r hp hq hr h d (2 * 0) ℓ hd hS ((L ⋙ Hp _ (n : ℤ)) ⋙ Sp _ ((0 : ℕ) : ℤ)) (hG _)
          t₆).hom.app x ≫
        (shriek k ⋙ Sp _ 0 ⋙ derivedPush q ⋙ Hp _ (2 * (d : ℤ))).map
          (eqToHom (by push_cast; rfl) ≫
            (lerayShriekTopReadNatIso i r hr 0 ℓ he hY ((L ⋙ Hp _ (n : ℤ)) ⋙ Sp _ ((0 : ℕ) : ℤ)) 0 t₅).hom.app x ≫
            (Hp _ (2 * ((0 : ℕ) : ℤ))).map ((derivedPush r).map ((Sp _ 0).map ((shriek i).map
              ((sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf X)).hom.app ((L ⋙ Hp _ (n : ℤ)).obj x)))))) := by
  haveI k1 : ∀ x, ((L ⋙ Hp _ (n : ℤ) ⋙ Sp _ (n : ℤ)).obj x).IsLE (n : ℤ) := fun x =>
    inferInstanceAs ((((L ⋙ Hp _ (n : ℤ)) ⋙ Sp _ (n : ℤ)).obj x).IsLE (n : ℤ))
  haveI k2 : ∀ x, (((L ⋙ Hp _ (n : ℤ) ⋙ Sp _ (n : ℤ)) ⋙ pullPlus (shriek i)).obj x).IsLE (n : ℤ) := fun x =>
    inferInstanceAs (((((L ⋙ Hp _ (n : ℤ)) ⋙ Sp _ (n : ℤ)) ⋙ pullPlus (shriek i)).obj x).IsLE (n : ℤ))
  haveI k3 : ∀ x, ((lerayShriekAb i r).obj ((L ⋙ Hp _ (n : ℤ) ⋙ Sp _ (n : ℤ)).obj x)).IsLE
      ((n + 2 * 0 : ℕ) : ℤ) := fun x => hB n x
  haveI z3 : ∀ x, ((lerayShriekAb i r).obj (((L ⋙ Hp _ (n : ℤ)) ⋙ Sp _ (n : ℤ)).obj x)).IsLE
      ((n + 2 * 0 : ℕ) : ℤ) := fun x => hB n x
  have hk := lerayTwoStepTopRead_kappa w j p k q i r hp hq hr h d 0 n ℓ hd he hY hS L hL (hG _) t₁ t₂ t₃ t₄ x
  have hz := lerayTwoStepTopRead_shift w j p k q i r hp hq hr h d ℓ hd he hY hS (L ⋙ Hp _ (n : ℤ)) n hG hB
    t₃ t₄ t₅ t₆ x
  have hEz : lerayProjectiveEdgeNatIso w j p k q i r hp hq hr h d (n + 2 * 0) ℓ hd hS
      ((L ⋙ Hp _ (n : ℤ)) ⋙ Sp _ (n : ℤ)) (hG _) t₄ =
      lerayProjectiveEdgeNatIso w j p k q i r hp hq hr h d (n + 2 * 0) ℓ hd hS (L ⋙ Hp _ (n : ℤ) ⋙ Sp _ (n : ℤ))
        (hG _) t₄ := rfl
  have hTz : lerayShriekTopReadNatIso i r hr 0 ℓ he hY ((L ⋙ Hp _ (n : ℤ)) ⋙ Sp _ (n : ℤ)) n t₃ =
      lerayShriekTopReadNatIso i r hr 0 ℓ he hY (L ⋙ Hp _ (n : ℤ) ⋙ Sp _ (n : ℤ)) n t₃ := rfl
  rw [hEz, hTz] at hz
  rw [hk, lerayShriekTopReadNatIso_truncation_shift j p hp d ℓ hdj hS L n t₁ x]
  exact trst_core hz (trst_shift _ _ (by push_cast; ring) _ _ rfl) (trst_id _ (eqToHom_refl _ _) _)
    (trst_eps _ _ _ _ rfl rfl)

end WeilConjectures.Etale
end

end
