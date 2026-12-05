-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.isClosedImmersion_of_disjointCover
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:51:45.551912+00:00
-- url     : https://prove2.me/submissions/245cc774-0286-44fd-a189-99eb71a822a0

import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.isClosedImmersion_of_disjointCover`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open AlgebraicGeometry CategoryTheory

namespace WeilConjectures.Etale.TraceFlat

/-- Each member of a disjoint open cover of a scheme is a closed immersion -/
theorem _root_.solution {Z : Scheme} {I : Type*}
    {P : I → Scheme} (e : ∀ i, P i ⟶ Z) (he : ∀ i, IsOpenImmersion (e i))
    (cover : ⋃ i, Set.range (e i) = Set.univ)
    (disjoint : ∀ i j, i ≠ j → Disjoint (Set.range (e i)) (Set.range (e j)))
    (i : I) : IsClosedImmersion (e i) := by
  letI : IsOpenImmersion (e i) := he i
  apply IsClosedImmersion.of_isPreimmersion
  rw [← isOpen_compl_iff]
  have h : (Set.range (e i))ᶜ = ⋃ j : {j // j ≠ i}, Set.range (e j.val) := by
    ext z
    constructor
    · intro hz
      have hcov : z ∈ ⋃ j, Set.range (e j) := cover ▸ Set.mem_univ z
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hcov
      exact Set.mem_iUnion.mpr ⟨⟨j, fun hj' ↦ hz (hj' ▸ hj)⟩, hj⟩
    · intro hz hi
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hz
      exact Set.disjoint_left.mp (disjoint j.val i j.property) hj hi
  rw [h]
  exact isOpen_iUnion fun j ↦ by
    letI : IsOpenImmersion (e j.val) := he j.val
    exact (e j.val).isOpenEmbedding.isOpen_range

end WeilConjectures.Etale.TraceFlat

end
