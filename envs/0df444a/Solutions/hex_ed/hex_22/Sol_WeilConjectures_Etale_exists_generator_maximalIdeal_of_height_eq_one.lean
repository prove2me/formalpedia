-- Prove2me | solution 1 for WeilConjectures.Etale.exists_generator_maximalIdeal_of_height_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:43.821308+00:00
-- url     : https://prove2.me/submissions/b7adcebe-9dbe-49fb-8db3-c31e772e72f0

import Mathlib
import Theorems.hex_d0.hex_ee.Thm_WeilConjectures_Etale_eq_of_le_of_height_eq_one

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_generator_maximalIdeal_of_height_eq_one`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open IsLocalRing

namespace WeilConjectures.Etale

/-- Localization of a normal noetherian domain at a height one prime has principal maximal ideal -/
theorem _root_.solution {A : Type} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] (p : Ideal A) [p.IsPrime] (hp : p.height = 1) :
    ∃ ϖ : Localization.AtPrime p, maximalIdeal (Localization.AtPrime p) = Ideal.span {ϖ} := by
  have hM : p.primeCompl ≤ nonZeroDivisors A := Ideal.primeCompl_le_nonZeroDivisors p
  haveI : IsDomain (Localization.AtPrime p) := IsLocalization.isDomain_of_le_nonZeroDivisors _ hM
  haveI : IsIntegrallyClosed (Localization.AtPrime p) :=
    isIntegrallyClosed_of_isLocalization (Localization.AtPrime p) p.primeCompl hM
  have hprimes : ∀ P : Ideal (Localization.AtPrime p), P ≠ ⊥ → P.IsPrime →
      P = maximalIdeal (Localization.AtPrime p) := by
    intro P hP hPp
    let q := P.comap (algebraMap A (Localization.AtPrime p))
    haveI : q.IsPrime := Ideal.comap_isPrime _ _
    have hqp : q ≤ p := by
      intro x hx
      by_contra hxp
      exact hPp.ne_top (Ideal.eq_top_of_isUnit_mem _ hx
        (IsLocalization.map_units (Localization.AtPrime p) (⟨x, hxp⟩ : p.primeCompl)))
    have hq0 : q ≠ ⊥ := by
      intro h
      apply hP
      rw [← IsLocalization.map_under p.primeCompl (Localization.AtPrime p) P]
      change Ideal.map _ q = ⊥
      rw [h, Ideal.map_bot]
    have hqeq := eq_of_le_of_height_eq_one hq0 hqp hp
    rw [← IsLocalization.map_under p.primeCompl (Localization.AtPrime p) P]
    change Ideal.map _ q = _
    rw [hqeq, Localization.AtPrime.map_eq_maximalIdeal]
  have htfae := tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (Localization.AtPrime p)
  have h4 : IsIntegrallyClosed (Localization.AtPrime p) ∧ ∀ P : Ideal (Localization.AtPrime p),
      P ≠ ⊥ → P.IsPrime → P = maximalIdeal (Localization.AtPrime p) := ⟨inferInstance, hprimes⟩
  have hprinc : (maximalIdeal (Localization.AtPrime p)).IsPrincipal := (htfae.out 3 4).mp h4
  obtain ⟨ϖ, hϖ⟩ := hprinc
  exact ⟨ϖ, hϖ⟩

end WeilConjectures.Etale
end

end
