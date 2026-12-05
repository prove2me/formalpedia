-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.isFrame_restr_iff
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:21:56.391846+00:00
-- url     : https://prove2.me/submissions/36f07f29-298b-4e03-b150-d835a3239ae2

import Mathlib
import Definitions.hex_c4.hex_cc.Def_WeilConjectures_TraceFormula_FinitenessCoverRestr

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.isFrame_restr_iff`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {X U : Scheme.{u}} (j : U ⟶ X) [AlgebraicGeometry.Etale j]

variable (L : SmallEtaleAbelianSheaf X) {M₀ : Type u} [AddCommGroup M₀]

/-- Frames of a restriction are frames of the sheaf -/
theorem _root_.solution {W : U.Etale} (f : M₀ →+ Γs (Lr j L) W) :
    IsFrame (L := Lr j L) f ↔ IsFrame (L := L) (W := (etaleMap j).obj W) f := by
  constructor
  · intro h V a
    let e := liftIso j a
    have key : Phi (L := L) (W := (etaleMap j).obj W) f a =
        (L.obj.map e.inv.op) ∘ Phi (L := L) (W := (etaleMap j).obj W) f
          ((etaleMap j).map (liftHom j a)) ∘ lcComap e.hom := by
      funext c
      have hc : c = lcComap e.inv (lcComap e.hom c) := rfl
      simp only [Function.comp_apply]
      rw [← Phi_natural, liftIso_inv_comp, ← hc]
    rw [key]
    refine (bijective_map_iso L e.symm).comp ((?_ : Function.Bijective _).comp ?_)
    · have := h _ (liftHom j a)
      rwa [show Phi (L := Lr j L) f (liftHom j a) = Phi (L := L) (W := (etaleMap j).obj W) f
        ((etaleMap j).map (liftHom j a)) from funext (Phi_restr j L f _)] at this
    · exact ⟨Function.LeftInverse.injective (g := lcComap e.inv) fun c ↦ rfl,
        Function.RightInverse.surjective (g := lcComap e.inv) fun c ↦ rfl⟩
  · intro h V a
    rw [show Phi (L := Lr j L) f a = Phi (L := L) (W := (etaleMap j).obj W) f
      ((etaleMap j).map a) from funext (Phi_restr j L f a)]
    exact h _ _

end WeilConjectures.TraceFormula.Finiteness
end

end
