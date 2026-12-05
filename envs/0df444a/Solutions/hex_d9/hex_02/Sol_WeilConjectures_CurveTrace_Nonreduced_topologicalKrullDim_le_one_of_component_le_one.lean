-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.topologicalKrullDim_le_one_of_component_le_one
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T23:45:46.270537+00:00
-- url     : https://prove2.me/submissions/d909e9bb-d4e5-491c-81e9-877622166288

import Mathlib
import Definitions.hex_ba.hex_31.Def_WeilConjectures_TraceFormula_CorollaryNoetherProjMain

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.topologicalKrullDim_le_one_of_component_le_one`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Topology Order

namespace WeilConjectures.CurveTrace.Nonreduced

private def restrictIrreducibleClosed {Y : Type} [TopologicalSpace Y]
    (C : Set Y) (D : IrreducibleCloseds Y) (hD : (D : Set Y) ⊆ C) :
    IrreducibleCloseds C := by
  refine ⟨Subtype.val ⁻¹' (D : Set Y), ?_, D.isClosed.preimage continuous_subtype_val⟩
  let inc : ↥(D : Set Y) → ↥C := Set.inclusion hD
  have hinc : Continuous inc := continuous_subtype_val.subtype_mk _
  have : IrreducibleSpace ↥(D : Set Y) := isIrreducible_iff_irreducibleSpace.mp D.isIrreducible
  have himage : inc '' Set.univ = Subtype.val ⁻¹' (D : Set Y) := by
    ext x
    constructor
    · rintro ⟨z, -, rfl⟩
      exact z.property
    · intro hx
      exact ⟨⟨x.val, hx⟩, Set.mem_univ _, Subtype.ext rfl⟩
  rw [← himage]
  exact (IrreducibleSpace.isIrreducible_univ _).image inc hinc.continuousOn

private theorem restrictIrreducibleClosed_lt {Y : Type} [TopologicalSpace Y]
    (C : Set Y) {D E : IrreducibleCloseds Y}
    (hD : (D : Set Y) ⊆ C) (hE : (E : Set Y) ⊆ C) (h : D < E) :
    restrictIrreducibleClosed C D hD < restrictIrreducibleClosed C E hE := by
  refine lt_of_le_not_ge (fun _ hx => h.le hx) (fun hback => h.not_ge ?_)
  intro x hx
  exact hback (show (⟨x, hE hx⟩ : C) ∈ restrictIrreducibleClosed C E hE from hx)

/-- A space whose irreducible components have dimension at most one has dimension at most one -/
theorem _root_.solution (Y : Type) [TopologicalSpace Y]
    (hdim : ∀ C : irreducibleComponents Y, topologicalKrullDim C.val ≤ 1) :
    topologicalKrullDim Y ≤ 1 := by
  rw [topologicalKrullDim, krullDim_le_one_iff]
  intro D
  by_cases hmin : IsMin D
  · exact Or.inl hmin
  right
  by_contra hmax
  obtain ⟨B, hBD⟩ := not_isMin_iff.mp hmin
  obtain ⟨E, hDE⟩ := not_isMax_iff.mp hmax
  obtain ⟨C, hc, hEC⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    (E : Set Y) E.isIrreducible
  have hDC : (D : Set Y) ⊆ C := (show (D : Set Y) ⊆ (E : Set Y) from hDE.le).trans hEC
  have hBC : (B : Set Y) ⊆ C := (show (B : Set Y) ⊆ (D : Set Y) from hBD.le).trans hDC
  have hbound := hdim ⟨C, hc⟩
  rw [topologicalKrullDim, krullDim_le_one_iff] at hbound
  rcases hbound (restrictIrreducibleClosed C D hDC) with hs | hs
  · exact hs.not_lt (restrictIrreducibleClosed_lt C hBC hDC hBD)
  · exact hs.not_lt (restrictIrreducibleClosed_lt C hDC hEC hDE)

end WeilConjectures.CurveTrace.Nonreduced
end

end
