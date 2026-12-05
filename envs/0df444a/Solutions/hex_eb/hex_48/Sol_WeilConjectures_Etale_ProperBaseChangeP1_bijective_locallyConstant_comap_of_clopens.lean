-- Prove2me | solution 1 for WeilConjectures.Etale.ProperBaseChangeP1.bijective_locallyConstant_comap_of_clopens
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:15:53.124335+00:00
-- url     : https://prove2.me/submissions/d613cd8f-9809-4d88-9fd2-111408db8d6e

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.ProperBaseChangeP1.bijective_locallyConstant_comap_of_clopens`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace WeilConjectures.Etale.ProperBaseChangeP1

universe u v

section Topology

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]

/-- Locally constant functions along a map bijective on clopen subsets -/
theorem _root_.solution [CompactSpace S] (g : C(S, T))
    (hinj : ∀ U V : Set T, IsClopen U → IsClopen V → g ⁻¹' U = g ⁻¹' V → U = V)
    (hsurj : ∀ W : Set S, IsClopen W → ∃ U : Set T, IsClopen U ∧ g ⁻¹' U = W) (M : Type v) :
    Function.Bijective (fun f : LocallyConstant T M ↦ f.comap g) := by
  classical
  constructor
  · intro f₁ f₂ h
    have hlc : IsLocallyConstant (fun t ↦ f₁ t = f₂ t) :=
      IsLocallyConstant.comp₂ f₁.isLocallyConstant f₂.isLocallyConstant (fun a b ↦ a = b)
    have hD : IsClopen {t | f₁ t = f₂ t} := by
      have := hlc.isClopen_fiber True
      simpa using this
    have hpre : g ⁻¹' {t | f₁ t = f₂ t} = g ⁻¹' Set.univ := by
      ext s
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact congrArg (fun φ : LocallyConstant S M ↦ φ s) h
    have := hinj _ _ hD isClopen_univ hpre
    ext t
    have ht : t ∈ {t | f₁ t = f₂ t} := by rw [this]; trivial
    exact ht
  · intro h
    have hlift : ∀ m : Set.range h, ∃ U : Set T, IsClopen U ∧ g ⁻¹' U = h ⁻¹' {m.1} :=
      fun m ↦ hsurj _ (h.isLocallyConstant.isClopen_fiber m.1)
    choose U hU hpre using hlift
    have hfin : Finite (Set.range h) := h.range_finite.to_subtype
    have hcov : ⋃ m, U m = Set.univ := by
      refine hinj _ _ (isClopen_iUnion_of_finite hU) isClopen_univ ?_
      ext s
      simp only [Set.preimage_iUnion, hpre, Set.mem_iUnion, Set.mem_preimage,
        Set.mem_singleton_iff, Set.mem_univ, iff_true]
      exact ⟨⟨h s, s, rfl⟩, rfl⟩
    have hdisj : ∀ m m' (t : T), t ∈ U m → t ∈ U m' → m = m' := by
      intro m m' t htm htm'
      by_contra hne
      have : U m ∩ U m' = ∅ := by
        refine hinj _ _ ((hU m).inter (hU m')) isClopen_empty ?_
        ext s
        simp only [Set.preimage_inter, hpre, Set.mem_inter_iff, Set.mem_preimage,
          Set.mem_singleton_iff, Set.preimage_empty, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2⟩
        exact hne (Subtype.ext (h1.symm.trans h2))
      exact (Set.eq_empty_iff_forall_notMem.mp this) t ⟨htm, htm'⟩
    have hmem : ∀ t : T, ∃ m, t ∈ U m := fun t ↦ by
      have : t ∈ ⋃ m, U m := by rw [hcov]; trivial
      exact Set.mem_iUnion.1 this
    let F : T → M := fun t ↦ ((hmem t).choose : Set.range h).1
    have hF : ∀ m t, t ∈ U m → F t = m := fun m t ht ↦
      congrArg Subtype.val (hdisj _ _ t (hmem t).choose_spec ht)
    have hFlc : IsLocallyConstant F := by
      rw [IsLocallyConstant.iff_exists_open]
      intro t
      obtain ⟨m, hm⟩ := hmem t
      exact ⟨U m, (hU m).isOpen, hm, fun t' ht' ↦ (hF m t' ht').trans (hF m t hm).symm⟩
    refine ⟨⟨F, hFlc⟩, ?_⟩
    ext s
    change F (g s) = h s
    have hs : g s ∈ U ⟨h s, s, rfl⟩ := by
      change s ∈ g ⁻¹' U ⟨h s, s, rfl⟩
      rw [hpre]
      rfl
    exact hF ⟨h s, s, rfl⟩ _ hs

end Topology

end WeilConjectures.Etale.ProperBaseChangeP1
end

end
