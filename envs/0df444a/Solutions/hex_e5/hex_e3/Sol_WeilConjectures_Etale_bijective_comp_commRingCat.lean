-- Prove2me | solution 1 for WeilConjectures.Etale.bijective_comp_commRingCat
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:20:45.897118+00:00
-- url     : https://prove2.me/submissions/30bf9bcf-9dc0-4447-b80d-9c1ce8977b3a

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.bijective_comp_commRingCat`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace WeilConjectures.Etale

/-- Composition of bijective ring maps -/
theorem _root_.solution {A B C : CommRingCat.{0}} (a : A ⟶ B) (b : B ⟶ C)
    (ha : Function.Bijective a) (hb : Function.Bijective b) : Function.Bijective (a ≫ b) := by
  have : ⇑(ConcreteCategory.hom (a ≫ b)) = ⇑(ConcreteCategory.hom b) ∘ ⇑(ConcreteCategory.hom a) :=
    funext fun x ↦ CategoryTheory.comp_apply a b x
  rw [this]
  exact hb.comp ha

end WeilConjectures.Etale
end

end
