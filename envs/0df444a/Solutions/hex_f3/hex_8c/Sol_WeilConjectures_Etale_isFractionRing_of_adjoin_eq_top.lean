-- Prove2me | solution 1 for WeilConjectures.Etale.isFractionRing_of_adjoin_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:48.31003+00:00
-- url     : https://prove2.me/submissions/448f7ef2-ea4a-45d3-bcb4-ccaa250b9e6c

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isFractionRing_of_adjoin_eq_top`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial

namespace WeilConjectures.Etale

/-- A subring containing generators has the extension as fraction field -/
theorem _root_.solution {O K F₂ : Type} [CommRing O] [IsDomain O] [Field K]
    [Algebra O K] [IsFractionRing O K] [Field F₂] [Algebra O F₂] [Algebra K F₂]
    [IsScalarTower O K F₂] {κ : Type} (w : κ → F₂) (hgen : Algebra.adjoin K (Set.range w) = ⊤)
    (E : Subring F₂) (hO : ∀ x : O, algebraMap O F₂ x ∈ E) (hw : ∀ k, w k ∈ E) :
    ∀ z : F₂, ∃ x ∈ E, ∃ y ∈ E, z = x / y := by
  let S' : Subfield F₂ := Subfield.closure (E : Set F₂)
  have hK : ∀ k : K, algebraMap K F₂ k ∈ S' := fun k ↦ by
    obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective (A := O) k
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact S'.div_mem (Subfield.subset_closure (hO x)) (Subfield.subset_closure (hO y))
  let T : Subalgebra K F₂ := { S'.toSubring with algebraMap_mem' := hK }
  have hle : Algebra.adjoin K (Set.range w) ≤ T :=
    Algebra.adjoin_le (by rintro _ ⟨k, rfl⟩; exact Subfield.subset_closure (hw k))
  intro z
  have hz : z ∈ S' := by
    have : z ∈ T := hle (hgen ▸ Algebra.mem_top)
    exact this
  obtain ⟨x, hx, y, hy, rfl⟩ := Subfield.mem_closure_iff.mp hz
  have hcl : Subring.closure (E : Set F₂) = E := Subring.closure_eq E
  rw [hcl] at hx hy
  exact ⟨x, hx, y, hy, rfl⟩

end WeilConjectures.Etale
end

end
