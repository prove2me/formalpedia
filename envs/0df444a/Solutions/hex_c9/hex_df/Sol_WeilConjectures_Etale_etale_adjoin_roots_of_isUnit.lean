-- Prove2me | solution 1 for WeilConjectures.Etale.etale_adjoin_roots_of_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:56:42.334641+00:00
-- url     : https://prove2.me/submissions/bebf228d-7a35-4f29-b088-5560a23bb0fe

import Mathlib
import Theorems.hex_36.hex_7d.Thm_WeilConjectures_Etale_etale_adjoin_root_of_isUnit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.etale_adjoin_roots_of_isUnit`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial

namespace WeilConjectures.Etale

/-- Adjoining n-th roots of units to a normal domain -/
theorem _root_.solution (B F₂ : Type) [CommRing B] [IsDomain B] [IsNoetherianRing B]
    [IsIntegrallyClosed B] [Field F₂] [Algebra B F₂] [FaithfulSMul B F₂] (n : ℕ)
    (hn : IsUnit (n : B)) {κ : Type} [Finite κ] (b : κ → B) (hb : ∀ k, IsUnit (b k))
    (w : κ → F₂) (hw : ∀ k, w k ^ n = algebraMap B F₂ (b k)) :
    Algebra.Etale B (Algebra.adjoin B (Set.range w)) ∧
      IsNoetherianRing (Algebra.adjoin B (Set.range w)) ∧
      IsIntegrallyClosed (Algebra.adjoin B (Set.range w)) := by
  classical
  haveI := Fintype.ofFinite κ
  have key : ∀ S : Finset κ, Algebra.Etale B (Algebra.adjoin B (w '' ↑S)) ∧
      IsNoetherianRing (Algebra.adjoin B (w '' ↑S)) ∧
      IsIntegrallyClosed (Algebra.adjoin B (w '' ↑S)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty, Set.image_empty, Algebra.adjoin_empty]
      let e := Algebra.botEquivOfInjective (R := B) (A := F₂)
        (FaithfulSMul.algebraMap_injective B F₂)
      exact ⟨Algebra.Etale.of_equiv e.symm, isNoetherianRing_of_ringEquiv B e.symm.toRingEquiv,
        (inferInstance : IsIntegrallyClosed B).of_equiv e.symm.toRingEquiv⟩
    | insert j S hj ih =>
      obtain ⟨het, hno, hic⟩ := ih
      set E := Algebra.adjoin B (w '' ↑S) with hE
      haveI := het
      haveI := hno
      haveI := hic
      haveI : FaithfulSMul E F₂ :=
        (faithfulSMul_iff_algebraMap_injective E F₂).mpr Subtype.val_injective
      have hu : IsUnit (algebraMap B E (b j)) := (hb j).map _
      have hnE : IsUnit (n : E) := by simpa using hn.map (algebraMap B E)
      obtain ⟨h1, -, h3, h4⟩ := etale_adjoin_root_of_isUnit E F₂ n hnE (algebraMap B E (b j)) hu
        (w j) (hw j)
      haveI : Algebra.Etale E (Algebra.adjoin E {w j}) := h1
      letI : Algebra B (Algebra.adjoin E {w j}) :=
        ((algebraMap E (Algebra.adjoin E {w j})).comp (algebraMap B E)).toAlgebra
      haveI : IsScalarTower B E (Algebra.adjoin E {w j}) := IsScalarTower.of_algebraMap_eq' rfl
      haveI : Algebra.Etale B (Algebra.adjoin E {w j}) := Algebra.Etale.comp B E _
      have heq : (Algebra.adjoin E {w j}).restrictScalars B =
          Algebra.adjoin B (w '' ↑(insert j S)) := by
        rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, Set.union_comm,
          Algebra.adjoin_union_eq_adjoin_adjoin]
      let e' : Algebra.adjoin E {w j} ≃ₐ[B] Algebra.adjoin B (w '' ↑(insert j S)) :=
        { toFun := fun x ↦ ⟨x.1, by rw [← heq]; exact x.2⟩
          invFun := fun x ↦ ⟨x.1, by
            have : x.1 ∈ (Algebra.adjoin E {w j}).restrictScalars B := by rw [heq]; exact x.2
            exact this⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          commutes' := fun _ ↦ rfl }
      haveI := h3
      haveI := h4
      exact ⟨Algebra.Etale.of_equiv e', isNoetherianRing_of_ringEquiv _ e'.toRingEquiv,
        (inferInstance : IsIntegrallyClosed (Algebra.adjoin E {w j})).of_equiv e'.toRingEquiv⟩
  have := key Finset.univ
  rwa [Finset.coe_univ, Set.image_univ] at this

end WeilConjectures.Etale
end

end
