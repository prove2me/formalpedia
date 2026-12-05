-- Prove2me | solution 1 for WeilConjectures.Etale.mem_range_of_locally
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:16:07.645537+00:00
-- url     : https://prove2.me/submissions/8585d0d8-cd2d-47ae-85fb-e5aca63f5e81

import Mathlib
import Definitions.hex_76.hex_31.Def_WeilConjectures_Etale_SheafLocalCriteria

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.mem_range_of_locally`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace WeilConjectures.Etale

universe u

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}

/-- A section locally in the image of an injective map is in the image -/
theorem _root_.solution {F G : Sheaf J AddCommGrpCat.{u + 1}} (ι : F ⟶ G)
    (hinj : ∀ Y, Function.Injective (ι.hom.app (op Y))) {V : C} (S : Sieve V) (hS : S ∈ J V)
    (s : ToType (G.obj.obj (op V)))
    (h : ∀ ⦃Y : C⦄ (f : Y ⟶ V), S f → ∃ t, ι.hom.app (op Y) t = G.obj.map f.op s) :
    ∃ t, ι.hom.app (op V) t = s := by
  choose x hx using h
  have hcomp : Presieve.FamilyOfElements.Compatible (P := F.obj ⋙ forget _)
      (fun Y f hf ↦ x f hf) := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ e
    apply hinj Z
    change ι.hom.app (op Z) (F.obj.map g₁.op (x f₁ h₁)) = ι.hom.app (op Z) (F.obj.map g₂.op (x f₂ h₂))
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ι.hom.naturality,
      ι.hom.naturality, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hx, hx,
      ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← G.obj.map_comp,
      ← G.obj.map_comp, ← op_comp, ← op_comp, e]
  obtain ⟨t, ht, -⟩ := (isSheaf_forget_ab F) S hS _ hcomp
  refine ⟨t, eq_of_locally G S hS _ _ fun Y f hf ↦ ?_⟩
  rw [← ConcreteCategory.comp_apply, ← ι.hom.naturality, ConcreteCategory.comp_apply]
  change ι.hom.app (op Y) ((F.obj ⋙ forget _).map f.op t) = _
  rw [ht f hf, hx]

section Exact

variable (S : ShortComplex (Sheaf J AddCommGrpCat.{u + 1}))
  (hinj : ∀ Y, Function.Injective (S.f.hom.app (op Y)))

end Exact

end WeilConjectures.Etale
end

end
