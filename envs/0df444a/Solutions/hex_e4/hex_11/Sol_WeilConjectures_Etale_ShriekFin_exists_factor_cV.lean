-- Prove2me | solution 1 for WeilConjectures.Etale.ShriekFin.exists_factor_cV
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:20:35.793145+00:00
-- url     : https://prove2.me/submissions/98ed558c-15ac-4f54-9f8c-1d3e337bc111

import Mathlib
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.ShriekFin.exists_factor_cV`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace WeilConjectures.Etale.ShriekFin

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}} (π : Y ⟶ X) [Etale π] [IsFinite π]

/-- Points of $A\times_XY$ off the graph lie in the off-diagonal part -/
theorem _root_.solution {A : Scheme.{0}} (a : A ⟶ Y) {Ω : Type} [Field Ω]
    (z : Spec (.of Ω) ⟶ pullback (a ≫ π) π)
    (h : z ≫ pullback.snd (a ≫ π) π ≠ z ≫ pullback.fst (a ≫ π) π ≫ a) :
    ∃ z' : Spec (.of Ω) ⟶ pullback (pullback.snd a (pullback.fst π π))
        (jCompl (pullback.diagonal π)),
      z = z' ≫ pullback.fst _ _ ≫ (pullbackRightPullbackFstIso π π a).hom := by
  let z₁ : Spec (.of Ω) ⟶ pullback a (pullback.fst π π) :=
    z ≫ (pullbackRightPullbackFstIso π π a).inv
  let p : Spec (.of Ω) ⟶ pullback π π := z₁ ≫ pullback.snd _ _
  have hp1 : p ≫ pullback.fst π π = z ≫ pullback.fst (a ≫ π) π ≫ a := by
    simp only [p, z₁, Category.assoc]
    rw [pullbackRightPullbackFstIso_inv_snd_fst]
  have hp2 : p ≫ pullback.snd π π = z ≫ pullback.snd (a ≫ π) π := by
    simp only [p, z₁, Category.assoc]
    rw [pullbackRightPullbackFstIso_inv_snd_snd]
  have hp : Set.range p ⊆ Set.range (jCompl (pullback.diagonal π)) := by
    rintro _ ⟨y, rfl⟩
    rcases openCompl_cover (pullback.diagonal π) (p y) with h1 | h1
    · exact h1
    · exfalso
      apply h
      have hr : Set.range p ⊆ Set.range (pullback.diagonal π) := by
        rintro _ ⟨y', rfl⟩
        rwa [Subsingleton.elim y' y]
      obtain ⟨q, hq⟩ : ∃ q, q ≫ pullback.diagonal π = p :=
        ⟨_, IsOpenImmersion.lift_fac (pullback.diagonal π) p hr⟩
      have e1 : p ≫ pullback.fst π π = p ≫ pullback.snd π π := by
        rw [← hq, Category.assoc, Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd]
      rw [← hp1, ← hp2, e1]
  let r := IsOpenImmersion.lift (jCompl (pullback.diagonal π)) p hp
  refine ⟨pullback.lift z₁ r (IsOpenImmersion.lift_fac _ _ _).symm, ?_⟩
  rw [pullback.lift_fst_assoc]
  simp only [z₁, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end WeilConjectures.Etale.ShriekFin
end

end
