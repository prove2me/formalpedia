-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_ne_zero_forall_isPullback
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:52:03.936218+00:00
-- url     : https://prove2.me/submissions/83f684c5-c338-4e3e-be39-5506a583f9ed

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_ne_zero_forall_isPullback`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Finiteness

universe u

/-- A property true near the generic fibre of a universally closed morphism holds after inverting one element -/
theorem _root_.solution (P : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtSource P] [P.IsStableUnderBaseChange]
    {B : Type u} [CommRing B] [IsDomain B] {X : Scheme.{u}} (h : X ⟶ Spec (.of B))
    [UniversallyClosed h]
    (hgen : ∀ x : X, (h.base x).asIdeal = ⊥ → ∃ V : X.Opens, x ∈ V ∧ P (V.ι ≫ h)) :
    ∃ b : B, b ≠ 0 ∧ ∀ (B' : Type u) [CommRing B'] [Algebra B B'],
      IsUnit (algebraMap B B' b) → ∀ {X' : Scheme.{u}} (g : X' ⟶ X) (h' : X' ⟶ Spec (.of B')),
        IsPullback g h' h (Spec.map (CommRingCat.ofHom (algebraMap B B'))) → P h' := by
  let S : Set X := {x | ∃ V : X.Opens, x ∈ V ∧ P (V.ι ≫ h)}
  have hS : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨V, hxV, hV⟩
    exact ⟨V, fun y hy ↦ ⟨V, hy, hV⟩, V.2, hxV⟩
  have hC : IsClosed (h.base '' Sᶜ) := h.isClosedMap _ hS.isClosed_compl
  let η : Spec (.of B) := ⟨⊥, Ideal.isPrime_bot⟩
  have hη : η ∉ h.base '' Sᶜ := by
    rintro ⟨x, hx, hxη⟩
    exact hx (hgen x (by rw [hxη]))
  obtain ⟨_, ⟨b, rfl⟩, hηb, hbC⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (a := η) hη hC.isOpen_compl
  have hb0 : b ≠ 0 := by
    intro hb
    exact hηb (by simp [hb])
  refine ⟨b, hb0, fun B' _ _ hu X' g h' sq ↦ ?_⟩
  have hmem : ∀ x' : X', g.base x' ∈ S := by
    intro x'
    by_contra hx
    have hmb : h.base (g.base x') ∈ (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum B)) := by
      have : h.base (g.base x') =
          (Spec.map (CommRingCat.ofHom (algebraMap B B'))).base (h'.base x') := by
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, sq.w]
      rw [this]
      change b ∉ ((Spec.map (CommRingCat.ofHom (algebraMap B B'))).base (h'.base x')).asIdeal
      change algebraMap B B' b ∉ (h'.base x').asIdeal
      exact fun hm ↦ (h'.base x').2.ne_top ((Ideal.eq_top_of_isUnit_mem _ hm hu))
    exact hbC hmb ⟨g.base x', hx, rfl⟩
  choose V hV hPV using hmem
  refine IsZariskiLocalAtSource.of_iSup_eq_top (fun x' ↦ g ⁻¹ᵁ V x') ?_ fun x' ↦ ?_
  · rw [eq_top_iff]
    intro y _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨y, hV y⟩
  · have sq1 := isPullback_morphismRestrict g (V x')
    have := sq1.paste_vert sq
    exact MorphismProperty.of_isPullback this (hPV x')

end WeilConjectures.TraceFormula.Finiteness
end

end
