-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_formallyEtale_away_of_fibre
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:16:18.550164+00:00
-- url     : https://prove2.me/submissions/e1feda63-ebcf-4c4d-ae58-916ed3a2972f

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_formallyEtale_away_of_fibre`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency false

universe u

/-- Étaleness at a fibre spreads to a neighbourhood -/
theorem _root_.solution {R C : Type u} [CommRing R] [CommRing C]
    [Algebra R C] [Algebra.FinitePresentation R C] [Algebra.IsIntegral R C] (p : Ideal R)
    [p.IsPrime]
    (h : ∀ (P : Ideal C) [P.IsPrime], P.comap (algebraMap R C) = p → Algebra.IsEtaleAt R P)
    (t : R) (ht : t ∉ p) :
    ∃ s ∉ p, Algebra.FormallyEtale R (Localization.Away (algebraMap R C s)) ∧
      s ∈ (Ideal.span {t}).radical := by
  set f := PrimeSpectrum.comap (algebraMap R C)
  have hZ : IsClosed (Algebra.etaleLocus R C)ᶜ := Algebra.isOpen_etaleLocus.isClosed_compl
  have hI : IsClosed (f '' (Algebra.etaleLocus R C)ᶜ) :=
    PrimeSpectrum.isClosedMap_comap_of_isIntegral (algebraMap R C)
      (fun x ↦ Algebra.IsIntegral.isIntegral x) _ hZ
  have hp : (⟨p, ‹_›⟩ : PrimeSpectrum R) ∈
      (f '' (Algebra.etaleLocus R C)ᶜ)ᶜ ∩ PrimeSpectrum.basicOpen t := by
    refine ⟨?_, ht⟩
    rintro ⟨Q, hQ, hQp⟩
    exact hQ (h Q.asIdeal (congrArg PrimeSpectrum.asIdeal hQp))
  obtain ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, hps, hsub⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hp
    (hI.isOpen_compl.inter (PrimeSpectrum.basicOpen t).isOpen)
  refine ⟨s, hps, ?_, ?_⟩
  · rw [← Algebra.basicOpen_subset_etaleLocus_iff]
    intro Q hQ
    by_contra hQZ
    have hfQ : f Q ∈ (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum R)) := hQ
    exact (hsub hfQ).1 ⟨Q, hQZ, rfl⟩
  · rw [← PrimeSpectrum.basicOpen_le_basicOpen_iff]
    intro x hx
    exact (hsub hx).2

end WeilConjectures.TraceFormula.Finiteness
end

end
