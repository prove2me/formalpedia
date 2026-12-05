-- Prove2me | solution 1 for WeilConjectures.Etale.restrCompIso_id_right
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:49:18.604333+00:00
-- url     : https://prove2.me/submissions/8eb092cb-875a-4ea6-b9a9-b8fc279a3a90

import Mathlib
import Theorems.hex_bb.hex_9a.Thm_WeilConjectures_Etale_restrIdIso_eq_site

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.restrCompIso_id_right`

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

namespace WeilConjectures.Etale

private theorem ctn0_chain {C₀ : Type*} [Category* C₀] {A B D : C₀} (f : A ⟶ B) (g : B ⟶ D)
    {k : A ⟶ D} (h : f ≫ g = k) : f ≫ 𝟙 B ≫ g = k := by
  rw [Category.id_comp, h]

private theorem ctn0_restr_eqToHom_app {A B : Scheme.{0}} {e e' : A ⟶ B} [Etale e] [Etale e'] (h : e = e')
    (hr : restr e = restr e') (F : SmallEtaleAbelianSheaf B) (U : (SmallEtaleSite A)ᵒᵖ) :
    ((eqToHom hr).app F).hom.app U =
      F.obj.map (eqToHom (by subst h; rfl : Opposite.op ((etaleMap e).obj U.unop) =
        Opposite.op ((etaleMap e').obj U.unop))) := by
  subst h
  simp

/-- Right unit law for the composition isomorphism of restrictions -/
theorem _root_.solution {X T : Scheme.{0}} (v : X ⟶ T) [Etale v] :
    (restrCompIso v (𝟙 T)).hom ≫ Functor.whiskerRight (restrIdIso T).hom (restr v) ≫
        (Functor.leftUnitor (restr v)).hom =
      eqToHom (by simp only [Category.comp_id]) := by
  rw [restrIdIso_eq_site]
  ext F U : 5
  rw [ctn0_restr_eqToHom_app (Category.comp_id v)]
  simp [restrCompIso, etaleMapCompIso, etaleMapIdIso]
  refine ctn0_chain _ _ ?_
  erw [← F.obj.map_comp, ← F.obj.map_id]
  congr 1

end WeilConjectures.Etale
end

end
