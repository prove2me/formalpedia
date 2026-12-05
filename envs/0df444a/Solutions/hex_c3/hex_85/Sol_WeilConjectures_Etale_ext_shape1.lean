-- Prove2me | solution 1 for WeilConjectures.Etale.ext_shape1
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:28.380011+00:00
-- url     : https://prove2.me/submissions/91ccae7d-d1e6-4d54-bf3d-b67ff82e6ee3

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.ext_shape1`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

/-- Reassociating compositions with degree-zero Ext classes (first form) -/
theorem _root_.solution {C : Type*} [Category* C] [Abelian C] [HasExt.{u + 1} C] {A₁ A₂ A₃ B₁ B₂ B₃ : C}
    (a : A₁ ⟶ A₂) (b : A₂ ⟶ A₃) (y : Ext.{u + 1} A₃ B₁ 1) (f : B₁ ⟶ B₂) (g : B₂ ⟶ B₃) :
    ((Ext.mk₀ a).comp (((Ext.mk₀ b).comp y (zero_add 1)).comp (Ext.mk₀ f) (add_zero 1))
      (zero_add 1)).comp (Ext.mk₀ g) (add_zero 1) =
      ((Ext.mk₀ (a ≫ b)).comp y (zero_add 1)).comp (Ext.mk₀ (f ≫ g)) (add_zero 1) := by
  simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀_assoc]

end WeilConjectures.Etale
end

end
