-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Proj.bijective_of_iso_source
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:00:58.39154+00:00
-- url     : https://prove2.me/submissions/3293b5c5-066c-4726-b224-10f904628fa7

import Mathlib
import Definitions.hex_b4.hex_6f.Def_WeilConjectures_TraceFormula_ProjBaseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Proj.bijective_of_iso_source`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Shift

variable {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [HasZeroObject 𝒞] [HasZeroObject 𝒟]
  [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ] [Preadditive 𝒞] [Preadditive 𝒟]
  [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive]
  [Pretriangulated 𝒞] [Pretriangulated 𝒟]
  (Φ : 𝒞 ⥤ 𝒟) [Φ.CommShift ℤ] [Φ.IsTriangulated]

/-- Bijectivity is invariant under isomorphism of the source -/
theorem _root_.solution {W W' X : 𝒞} (e : W ≅ W')
    (h : Function.Bijective (mapHom Φ W X)) : Function.Bijective (mapHom Φ W' X) := by
  have hc : (fun f : W' ⟶ X ↦ Φ.map e.hom ≫ mapHom Φ W' X f) =
      (fun g : Φ.obj W ⟶ Φ.obj X ↦ g) ∘ mapHom Φ W X ∘ (fun f : W' ⟶ X ↦ e.hom ≫ f) := by
    funext f
    exact (Φ.map_comp _ _).symm
  have h₁ : Function.Bijective (fun f : W' ⟶ X ↦ e.hom ≫ f) := bijective_precomp e.hom
  have h₂ : Function.Bijective (fun g : Φ.obj W' ⟶ Φ.obj X ↦ Φ.map e.hom ≫ g) :=
    bijective_precomp (Φ.map e.hom)
  have h₃ : Function.Bijective ((fun g : Φ.obj W' ⟶ Φ.obj X ↦ Φ.map e.hom ≫ g) ∘ mapHom Φ W' X) :=
    by
      change Function.Bijective (fun f : W' ⟶ X ↦ Φ.map e.hom ≫ mapHom Φ W' X f)
      rw [hc]
      exact Function.bijective_id.comp (h.comp h₁)
  exact (Function.Bijective.of_comp_iff' h₂ _).1 h₃

variable {Φ}

end Shift

section Gabber

open Abelian DerivedCategory

universe w w' t t' u u' v v'

variable {𝒜 : Type u}
  [Category.{v} 𝒜]
  [Abelian 𝒜]
  [HasExt.{w} 𝒜]
  [HasDerivedCategory.{t} 𝒜]
  {ℬ : Type u'}
  [Category.{v'} ℬ]
  [Abelian ℬ]
  [HasExt.{w'} ℬ]
  [HasDerivedCategory.{t'} ℬ]
  (R : 𝒜 ⥤ ℬ)
  [R.Additive]
  [PreservesFiniteLimits R]
  [PreservesFiniteColimits R]

end Gabber

section TExact

open DerivedCategory

variable {𝒜 ℬ : Type*} [Category* 𝒜] [Abelian 𝒜] [HasDerivedCategory 𝒜] [Category* ℬ] [Abelian ℬ]
  [HasDerivedCategory ℬ] (G : 𝒜 ⥤ ℬ) [G.Additive] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G]

end TExact

section Etale

open AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale DerivedCategory

section BC

variable {X Y X' Y' : Scheme.{0}}
  {f : Y ⟶ X}
  {g : X' ⟶ X}
  {f' : Y' ⟶ X'}
  {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g)
  {F : SmallEtaleAbelianSheaf Y}
  (R : InjectiveResolution F)

end BC

end Etale

end WeilConjectures.TraceFormula.Proj
end

end
