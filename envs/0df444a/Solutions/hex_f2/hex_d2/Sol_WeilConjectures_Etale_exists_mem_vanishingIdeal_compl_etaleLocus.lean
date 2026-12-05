-- Prove2me | solution 1 for WeilConjectures.Etale.exists_mem_vanishingIdeal_compl_etaleLocus
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:19.826878+00:00
-- url     : https://prove2.me/submissions/6539a9f6-98c7-4277-aff1-4b1da294479d

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_mem_vanishingIdeal_compl_etaleLocus`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

namespace WeilConjectures.Etale

/-- An element of S vanishing on the non-étale locus -/
theorem _root_.solution (B₂ C : Type) [CommRing B₂] [CommRing C]
    [Algebra B₂ C] [Algebra.FinitePresentation B₂ C] (S : Submonoid C)
    (h : ∀ (Q : Ideal C) [Q.IsPrime], Disjoint (Q : Set C) S → Algebra.IsEtaleAt B₂ Q) :
    ∃ x ∈ S, x ∈ PrimeSpectrum.vanishingIdeal (Algebra.etaleLocus B₂ C)ᶜ := by
  by_contra hne
  push Not at hne
  have hd : Disjoint ((PrimeSpectrum.vanishingIdeal (Algebra.etaleLocus B₂ C)ᶜ : Ideal C) : Set C)
      S := Set.disjoint_left.mpr fun x hx hxS ↦ hne x hxS hx
  obtain ⟨Q, hQ, hIQ, hQS⟩ := Ideal.exists_le_prime_disjoint _ S hd
  have hcl : IsClosed (Algebra.etaleLocus B₂ C)ᶜ := (Algebra.isOpen_etaleLocus).isClosed_compl
  have hmem : (⟨Q, hQ⟩ : PrimeSpectrum C) ∈ (Algebra.etaleLocus B₂ C)ᶜ := by
    rw [← hcl.closure_eq, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
    exact hIQ
  exact hmem (h Q hQS)

end WeilConjectures.Etale
end

end
