-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Glue.conj_eq_of_unit
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:04:43.398565+00:00
-- url     : https://prove2.me/submissions/db1c4f39-35bb-4749-ba1d-f1f76037cfd5

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Glue.conj_eq_of_unit`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Glue

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Conj

variable {C D : Type*} [Category C] [Category D]

/-- A conjugate transformation is determined by the units -/
theorem _root_.solution {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (α : L₂ ⟶ L₁) (β : R₁ ⟶ R₂)
    (h : ∀ c, adj₂.unit.app c ≫ R₂.map (α.app c) = adj₁.unit.app c ≫ β.app (L₁.obj c)) :
    conjugateEquiv adj₁ adj₂ α = β := by
  ext d
  have e1 := (conjugateEquiv adj₁ adj₂ α).naturality (adj₁.counit.app d)
  have e2 := β.naturality (adj₁.counit.app d)
  have t := adj₁.right_triangle_components d
  simp only [Functor.id_obj, Functor.comp_obj] at e1 e2
  calc (conjugateEquiv adj₁ adj₂ α).app d
      = (adj₁.unit.app (R₁.obj d) ≫ R₁.map (adj₁.counit.app d)) ≫
          (conjugateEquiv adj₁ adj₂ α).app d := by rw [t]; simp
    _ = adj₁.unit.app (R₁.obj d) ≫ (conjugateEquiv adj₁ adj₂ α).app _ ≫
          R₂.map (adj₁.counit.app d) := by rw [Category.assoc, e1]
    _ = adj₂.unit.app (R₁.obj d) ≫ R₂.map (α.app _) ≫ R₂.map (adj₁.counit.app d) := by
          rw [← Category.assoc, unit_conjugateEquiv, Category.assoc]
    _ = adj₁.unit.app (R₁.obj d) ≫ β.app _ ≫ R₂.map (adj₁.counit.app d) := by
          rw [← Category.assoc, h, Category.assoc]
    _ = β.app d := by rw [← e2, ← Category.assoc, t]; simp

end Conj

end WeilConjectures.TraceFormula.Glue
end

end
