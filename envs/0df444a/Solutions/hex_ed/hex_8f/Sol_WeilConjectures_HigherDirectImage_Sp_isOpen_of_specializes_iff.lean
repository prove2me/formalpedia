-- Prove2me | solution 1 for WeilConjectures.HigherDirectImage.Sp.isOpen_of_specializes_iff
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:51:54.074247+00:00
-- url     : https://prove2.me/submissions/d6953644-6528-4e58-80ca-aeeef43df524

import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.HigherDirectImage.Sp.isOpen_of_specializes_iff`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

namespace WeilConjectures.HigherDirectImage.Sp

open TopologicalSpace

variable {X : Type*} [TopologicalSpace X] [NoetherianSpace X] [QuasiSober X]

/-- A subset of a noetherian quasi-sober space stable under specialization and generization is open -/
theorem _root_.solution (E : Set X) (hE : ∀ x y : X, x ⤳ y → (x ∈ E ↔ y ∈ E)) :
    IsOpen E := by
  classical
  let C : Set (Set X) := {Z | Z ∈ irreducibleComponents X ∧ Disjoint Z E}
  have hC : Set.Finite C :=
    (NoetherianSpace.finite_irreducibleComponents (α := X)).subset fun Z hZ ↦ hZ.1
  have hcompl : Eᶜ = ⋃₀ C := by
    ext y
    constructor
    · intro hy
      obtain ⟨Z, hZ, hyZ⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible {y}
        isIrreducible_singleton
      refine ⟨Z, ⟨hZ, Set.disjoint_left.2 fun e heZ heE ↦ hy ?_⟩, hyZ rfl⟩
      have hcl : IsClosed Z := isClosed_of_mem_irreducibleComponents Z hZ
      have hg := hZ.1.isGenericPoint_genericPoint_closure
      rw [hcl.closure_eq] at hg
      exact (hE _ _ (hg.specializes (hyZ rfl))).1 ((hE _ _ (hg.specializes heZ)).2 heE)
    · rintro ⟨Z, ⟨-, hdisj⟩, hyZ⟩ hyE
      exact Set.disjoint_left.1 hdisj hyZ hyE
  have hclosed : IsClosed (⋃₀ C) := by
    rw [Set.sUnion_eq_biUnion]
    exact hC.isClosed_biUnion fun Z hZ ↦ isClosed_of_mem_irreducibleComponents Z hZ.1
  rw [← isClosed_compl_iff, hcompl]
  exact hclosed

end WeilConjectures.HigherDirectImage.Sp

end
