-- Prove2me | solution 1 for WeilConjectures.Etale.L5.lerayThroughOpenIso_grid
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:51:07.034307+00:00
-- url     : https://prove2.me/submissions/73b04d11-a524-4406-be1c-a7e831337b3f

import Mathlib
import Definitions.hex_05.hex_3e.Def_WeilConjectures_Etale_L5_LerayThroughOpenIsoGridDefs
import Theorems.hex_c2.hex_07.Thm_WeilConjectures_Etale_DerivedPushCocycle_derivedPushCompositionNatIso_assoc
import Theorems.hex_db.hex_e6.Thm_WeilConjectures_Etale_L5ex_lerayOpenExchangeNatIso_inv_vcomp
import Theorems.hex_c3.hex_f2.Thm_WeilConjectures_Etale_lerayThroughOpenIso_hom_app

attribute [local instance] WeilConjectures.Etale.L5.l5ShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.L5.lerayThroughOpenIso_grid`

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
open WeilConjectures.TraceFormula.Additivity (LocallyProjective pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb lerayOpenExchangeNatIso LerayLevelDiagram derivedPushCompositionNatIso)

namespace WeilConjectures.Etale.L5

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private lemma front_gen {T₁ T₂ M S : Scheme.{0}} (β : T₁ ⟶ T₂) (b : T₂ ⟶ M) (q : M ⟶ S)
    {A A' : DerivedCategory.Plus (SmallEtaleAbelianSheaf T₁)} (e : A' = A)
    (h' : (derivedPush ((β ≫ b) ≫ q)).obj A' = (derivedPush (β ≫ b ≫ q)).obj A) :
    (derivedPushCompositionNatIso (β ≫ b) q).hom.app A' ≫
        (derivedPush q).map ((derivedPushCompositionNatIso β b).hom.app A') ≫
        (derivedPush q).map ((derivedPush b).map ((derivedPush β).map (eqToHom e))) =
      eqToHom h' ≫ (derivedPushCompositionNatIso β (b ≫ q)).hom.app A ≫
        (derivedPushCompositionNatIso b q).hom.app ((derivedPush β).obj A) := by
  subst e
  have hc := congrArg (fun α ↦ α.app A') (DerivedPushCocycle.derivedPushCompositionNatIso_assoc β b q)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.comp_id, eqToHom_app] at hc
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp] at hc ⊢
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  exact hc

/-- Pasting of the passage through an open subset along a grid of cartesian squares -/
theorem _root_.solution {𝕜 : Type} [Field 𝕜] [PerfectField 𝕜]
    {X A₁ A₁₂ T₁ Y₁ A₂ T₂ Y M S : Scheme.{0}} (v₁ : X ⟶ A₁) [IsOpenImmersion v₁]
    (τ : A₁ ⟶ A₁₂) [IsOpenImmersion τ] (t₁₂ : A₁₂ ⟶ T₁) [IsOpenImmersion t₁₂] (s₁ : A₁ ⟶ Y₁)
    (π : A₁₂ ⟶ A₂) [IsProper π] (hπ : LocallyProjective 𝕜 π) (β : T₁ ⟶ T₂) [IsProper β]
    (hβ : LocallyProjective 𝕜 β) (v₂ : Y₁ ⟶ A₂) [IsOpenImmersion v₂] (t₂ : A₂ ⟶ T₂)
    [IsOpenImmersion t₂] (s₂ : A₂ ⟶ Y) (b : T₂ ⟶ M) [IsProper b] (hb : LocallyProjective 𝕜 b)
    (hβb : LocallyProjective 𝕜 (β ≫ b)) (k : Y ⟶ M) [IsOpenImmersion k] (q : M ⟶ S)
    (H₁₂ : IsPullback t₁₂ π β t₂) (Hτ : IsPullback τ s₁ π v₂) (H₂ : IsPullback t₂ s₂ b k)
    (Hc : IsPullback (τ ≫ t₁₂) s₁ β (v₂ ≫ t₂)) (Hv : IsPullback t₁₂ (π ≫ s₂) (β ≫ b) k)
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : LerayLevelDiagram E) (hE' : LerayLevelDiagram (E ⋙ lerayShriekAb v₁ s₁)) (x : D) :
    (lerayThroughOpenIso t₁₂ (π ≫ s₂) (β ≫ b) hβb k Hv (v₁ ≫ τ) q E hE).hom.app x =
      eqToHom (by rw [shriekAb_congr₂ (Category.assoc v₁ τ t₁₂) (Category.assoc β b q)]) ≫
        (lerayThroughOpenIso (τ ≫ t₁₂) s₁ β hβ (v₂ ≫ t₂) Hc v₁ (b ≫ q) E hE).hom.app x ≫
        (lerayThroughOpenIso t₂ s₂ b hb k H₂ v₂ q (E ⋙ lerayShriekAb v₁ s₁) hE').hom.app x ≫
        (lerayShriekAb k q).map ((lerayThroughOpenIso τ s₁ π hπ v₂ Hτ v₁ s₂ E hE).inv.app x) := by
  have hCinv : (lerayThroughOpenIso τ s₁ π hπ v₂ Hτ v₁ s₂ E hE).inv.app x =
      (derivedPush s₂).map ((lerayOpenExchangeNatIso τ s₁ π hπ v₂ Hτ v₁ E hE).hom.app x) ≫
        (derivedPushCompositionNatIso π s₂).inv.app ((pullPlus (shriek (v₁ ≫ τ))).obj (E.obj x)) := by
    rw [← cancel_epi ((lerayThroughOpenIso τ s₁ π hπ v₂ Hτ v₁ s₂ E hE).hom.app x), Iso.hom_inv_id_app,
      lerayThroughOpenIso_hom_app]
    simp only [Category.assoc]
    erw [← Functor.map_comp_assoc (derivedPush s₂), Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
      Category.id_comp, Iso.hom_inv_id_app]
    rfl
  have hx := L5ex.lerayOpenExchangeNatIso_inv_vcomp v₁ τ t₁₂ s₁ π hπ β hβ v₂ t₂ s₂ b hb hβb k
    H₁₂ Hτ H₂ Hc Hv E hE hE' x
  have n := (derivedPushCompositionNatIso b q).hom.naturality
    ((lerayOpenExchangeNatIso (τ ≫ t₁₂) s₁ β hβ (v₂ ≫ t₂) Hc v₁ E hE).inv.app x)
  simp only [Functor.comp_map] at n
  have fr := front_gen β b q
    (A' := (pullPlus (shriek ((v₁ ≫ τ) ≫ t₁₂))).obj (E.obj x))
    (A := (pullPlus (shriek (v₁ ≫ τ ≫ t₁₂))).obj (E.obj x))
    (by rw [pullPlus_shriek_congr (Category.assoc v₁ τ t₁₂)])
    (by rw [pullPlus_shriek_congr (Category.assoc v₁ τ t₁₂), Category.assoc])
  rw [lerayThroughOpenIso_hom_app, lerayThroughOpenIso_hom_app, lerayThroughOpenIso_hom_app, hCinv, hx]
  have n' : ∀ {Z : DerivedCategory.Plus (SmallEtaleAbelianSheaf S)}
      (g : (derivedPush b ⋙ derivedPush q).obj
        ((pullPlus (shriek (v₂ ≫ t₂))).obj ((E ⋙ lerayShriekAb v₁ s₁).obj x)) ⟶ Z),
      (derivedPush (b ≫ q)).map
          ((lerayOpenExchangeNatIso (τ ≫ t₁₂) s₁ β hβ (v₂ ≫ t₂) Hc v₁ E hE).inv.app x) ≫
        (derivedPushCompositionNatIso b q).hom.app
          ((pullPlus (shriek (v₂ ≫ t₂))).obj ((E ⋙ lerayShriekAb v₁ s₁).obj x)) ≫ g =
      (derivedPushCompositionNatIso b q).hom.app
          ((derivedPush β).obj ((pullPlus (shriek (v₁ ≫ τ ≫ t₁₂))).obj (E.obj x))) ≫
        (derivedPush q).map
          ((derivedPush b).map ((lerayOpenExchangeNatIso (τ ≫ t₁₂) s₁ β hβ (v₂ ≫ t₂) Hc v₁ E hE).inv.app x)) ≫ g :=
    fun g ↦ by
      have := congrArg (· ≫ g) n
      simp only [Category.assoc] at this
      exact this
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% fr, n']
  rfl

end WeilConjectures.Etale.L5
end

end
