-- Prove2me | solution 1 for WeilConjectures.Etale.lerayShriekCorner_firstTop_twoStep
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T03:36:16.55229+00:00
-- url     : https://prove2.me/submissions/27d0e9a1-6e91-435f-bf6b-7e53ee2e98ed

import Mathlib
import Definitions.hex_43.hex_cd.Def_WeilConjectures_Etale_LerayShriekCornerAppDefs
import Theorems.hex_8a.hex_f3.Thm_WeilConjectures_Etale_lerayShriekAb_single_isLE
import Theorems.hex_f9.hex_c0.Thm_WeilConjectures_Etale_lerayTwoStepTopRead_deg

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayShriekCorner_firstTop_twoStep`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb LerayLevelDiagram lerayProjectiveEdgeNatIso lerayShriekTopReadNatIso exactPlusSingleNatIso)

open private WeilConjectures.PoincareDuality.TraceFK.singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat
local notation "sH" => WeilConjectures.PoincareDuality.TraceFK.singleHomology
local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

attribute [local instance] WeilConjectures.Etale.s1ShriekLimits

private theorem rs_h3_abs {𝒞 : Type*} [Category* 𝒞] {M1 A3 A4 A5 A8' K0 Y3 N2 M3 : 𝒞}
    {TR1 TR1' : M1 ⟶ A3} {B1 B1' : A3 ⟶ A4} {τ2 : A4 ⟶ A5} {τ3' : A5 ⟶ A8'} {Ed2K Ed2K' : A8' ⟶ K0}
    {CFZt CFZt' : K0 ⟶ Y3} {τt : M1 ⟶ N2} {Ed2L Ed2L' : N2 ⟶ M3} {CFa CFa' : M3 ⟶ Y3} {e0 : N2 ⟶ M1}
    {e2 : A4 ⟶ A8'}
    (ht : Ed2L' ≫ CFa' = e0 ≫ TR1' ≫ B1' ≫ e2 ≫ Ed2K' ≫ CFZt') (hTR : TR1 = TR1') (hB : B1 = B1')
    (hK : Ed2K = Ed2K') (hZ : CFZt = CFZt') (hL : Ed2L = Ed2L') (hA : CFa = CFa')
    (h0 : τt ≫ e0 = 𝟙 M1) (h2 : τ2 ≫ τ3' = e2) :
    TR1 ≫ B1 ≫ τ2 ≫ τ3' ≫ Ed2K ≫ CFZt = τt ≫ Ed2L ≫ CFa := by
  subst hTR hB hK hZ hL hA
  rw [ht, reassoc_of% h0, ← h2]
  simp only [Category.assoc]

set_option backward.isDefEq.respectTransparency.types false in

/-- Two-step reading of the Leray corner for a first step of top degree -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    {X T E S Q₁ Q M₁ M₂ : Scheme.{0}} (w : S ⟶ Spec (.of K))
    (k₁ : T ⟶ Q₁) [IsOpenImmersion k₁] (q₁ : Q₁ ⟶ S) [IsProper q₁]
    (k : E ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i₂ : T ⟶ M₂) [IsOpenImmersion i₂] (r₂ : M₂ ⟶ E) [IsProper r₂]
    (i₁ : X ⟶ M₁) [IsOpenImmersion i₁] (r₁ : M₁ ⟶ T)
    [LocallyOfFiniteType (q₁ ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace T] [IsLocallyNoetherian S] [IsLocallyNoetherian E]
    (hq₁ : LocallyProjective K q₁) (hq : LocallyProjective K q) (hr₂ : LocallyProjective K r₂)
    (h₂ : k₁ ≫ q₁ = ((i₂ ≫ r₂) ≫ k) ≫ q) (d e ℓ : ℕ)
    (hd₁ : ∀ s : S, topologicalKrullDim ↥((k₁ ≫ q₁).base ⁻¹' {s}) ≤ d)
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ d)
    (he₂ : ∀ s : E, topologicalKrullDim ↥((i₂ ≫ r₂).base ⁻¹' {s}) ≤ 0)
    (hS : IsUnit (ℓ : Γ(S, ⊤))) (hE : IsUnit (ℓ : Γ(E, ⊤)))
    {D : Type*} [Category* D] (G : D ⥤ SmallEtaleAbelianSheaf X)
    (hL : LerayLevelDiagram ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁))
    (hGa : ∀ a : ℤ, LerayLevelDiagram ((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) a))
    (base : ∀ x, ((lerayShriekAb i₂ r₂).obj ((Sp _ 0).obj ((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)).obj x))).IsLE 0)
    [∀ x, (((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁).obj x).IsLE ((2 * e : ℕ) : ℤ)]
    [∀ x, ((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ pullPlus (shriek i₂)).obj x).IsLE ((2 * e : ℕ) : ℤ)]
    [∀ x, ((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ pullPlus (shriek k₁)).obj x).IsLE ((2 * e : ℕ) : ℤ)]
    [∀ x, ((lerayShriekAb i₂ r₂).obj (((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁).obj x)).IsLE ((2 * e + 2 * 0 : ℕ) : ℤ)]
    [∀ x, (((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)).obj x).IsLE ((0 : ℕ) : ℤ)]
    [∀ x, ((((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)) ⋙ pullPlus (shriek i₂)).obj x).IsLE ((0 : ℕ) : ℤ)]
    [∀ x, ((lerayShriekAb i₂ r₂).obj (((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)).obj x)).IsLE ((2 * 0 : ℕ) : ℤ)]
    [∀ x, (((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)).obj x).IsLE ((2 * e : ℕ) : ℤ)]
    [∀ x, ((((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ pullPlus (shriek i₂)).obj x).IsLE ((2 * e : ℕ) : ℤ)]
    (ht₁ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj ((lerayShriekAb i₁ r₁).obj ((G ⋙ Sp _ 0).obj x))) = 0)
    (t₂ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj ((lerayShriekAb i₂ r₂).obj (((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁).obj x))) = 0)
    (t₃ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj (((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)).obj x)) = 0)
    (t₄ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj ((lerayShriekAb i₂ r₂).obj (((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)).obj x))) = 0)
    (t₅ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj (((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)).obj x)) = 0)
    (t₆ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj ((lerayShriekAb i₂ r₂).obj (((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)).obj x))) = 0)
    (x : D) :
    (lerayShriekTopReadNatIso k₁ q₁ hq₁ d ℓ hd₁ hS ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) (2 * e) ht₁).hom.app x ≫
      (derivedPush q₁ ⋙ Hp _ (2 * (d : ℤ))).map ((exactPlusSingleNatIso (shriek k₁) 0).inv.app
        ((Hp _ ((2 * e : ℕ) : ℤ)).obj ((lerayShriekAb i₁ r₁).obj ((G ⋙ Sp _ 0).obj x)))) ≫
      eqToHom (congrArg (fun n ↦ (Hp (SmallEtaleAbelianSheaf S) n).obj ((derivedPush q₁).obj
          ((pullPlus (shriek k₁)).obj ((Sp _ 0).obj ((Hp _ ((2 * e : ℕ) : ℤ)).obj ((lerayShriekAb i₁ r₁).obj ((G ⋙ Sp _ 0).obj x)))))))
        (by push_cast; ring : 2 * (d : ℤ) = ((2 * d : ℕ) : ℤ))) ≫
      eqToHom (congrArg (fun n ↦ (Hp (SmallEtaleAbelianSheaf S) n).obj ((lerayShriekAb k₁ q₁).obj (((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)).obj x)))
        (by push_cast; ring : ((2 * d : ℕ) : ℤ) = ((2 * 0 : ℕ) : ℤ) + 2 * (d : ℤ))) ≫
      (lerayProjectiveEdgeNatIso w k₁ q₁ k q i₂ r₂ hq₁ hq hr₂ h₂ d (2 * 0) ℓ hd hS ((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)) (hGa _) t₆).hom.app x ≫
      (shriek k ⋙ Sp _ 0 ⋙ derivedPush q ⋙ Hp (SmallEtaleAbelianSheaf S) (2 * (d : ℤ))).map
        (eqToHom (congrArg (fun n ↦ (Hp (SmallEtaleAbelianSheaf E) n).obj ((lerayShriekAb i₂ r₂).obj (((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)).obj x)))
            (by simp : ((2 * 0 : ℕ) : ℤ) = ((0 : ℕ) : ℤ) + 2 * ((0 : ℕ) : ℤ))) ≫
          (lerayShriekTopReadNatIso i₂ r₂ hr₂ 0 ℓ he₂ hE ((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)) 0 t₅).hom.app x ≫
          (Hp _ (2 * ((0 : ℕ) : ℤ))).map ((derivedPush r₂).map ((Sp _ 0).map ((shriek i₂).map
            ((sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf T)).hom.app ((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)).obj x)))))) =
    eqToHom (congrArg (fun n ↦ (Hp (SmallEtaleAbelianSheaf S) n).obj ((lerayShriekAb k₁ q₁).obj (((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁).obj x)))
        (by push_cast; ring : ((2 * e : ℕ) : ℤ) + 2 * (d : ℤ) = ((2 * e + 2 * 0 : ℕ) : ℤ) + 2 * (d : ℤ))) ≫
      (lerayProjectiveEdgeNatIso w k₁ q₁ k q i₂ r₂ hq₁ hq hr₂ h₂ d (2 * e + 2 * 0) ℓ hd hS ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) hL t₂).hom.app x ≫
      (shriek k ⋙ Sp _ 0 ⋙ derivedPush q ⋙ Hp (SmallEtaleAbelianSheaf S) (2 * (d : ℤ))).map
        (eqToHom (congrArg (fun n ↦ (Hp (SmallEtaleAbelianSheaf E) n).obj ((lerayShriekAb i₂ r₂).obj (((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁).obj x)))
            (by push_cast; ring : ((2 * e + 2 * 0 : ℕ) : ℤ) = ((2 * e : ℕ) : ℤ) + 2 * ((0 : ℕ) : ℤ))) ≫
          (lerayShriekTopReadNatIso i₂ r₂ hr₂ 0 ℓ he₂ hE ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) (2 * e) ht₁).hom.app x) := by
  have ht := lerayTwoStepTopRead_deg w k₁ q₁ k q i₂ r₂ hq₁ hq hr₂ h₂ d (2 * e) ℓ hd hd₁ he₂ hE hS ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) hL hGa
    (fun a x ↦ lerayShriekAb_single_isLE i₂ r₂ _ (base x) a) ht₁ t₂ t₃ t₄ t₅ t₆ x
  exact rs_h3_abs ht rfl rfl rfl rfl rfl rfl ((eqToHom_trans _ _).trans (eqToHom_refl _ _)) (eqToHom_trans _ _)

end WeilConjectures.Etale
end

end
