-- Prove2me | solution 1 for WeilConjectures.Etale.prime_of_monic_irreducible_of_isIntegrallyClosed
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:28:15.302017+00:00
-- url     : https://prove2.me/submissions/57c322d3-982e-4443-8b6f-7fd435d6d5e9

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.prime_of_monic_irreducible_of_isIntegrallyClosed`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsLocalRing

namespace WeilConjectures.Etale

/-- Monic irreducible polynomials over an integrally closed domain are prime -/
theorem _root_.solution {D : Type} [CommRing D] [IsDomain D]
    [IsIntegrallyClosed D] {f : D[X]} (hm : f.Monic) (hirr : Irreducible f) : Prime f := by
  have hinj : Function.Injective (algebraMap D (FractionRing D)) := IsFractionRing.injective _ _
  have hK : Prime (f.map (algebraMap D (FractionRing D))) :=
    ((Monic.irreducible_iff_irreducible_map_fraction_map (K := FractionRing D) hm).mp hirr).prime
  refine ⟨hm.ne_zero, hirr.not_isUnit, fun g h hgh ↦ ?_⟩
  have h1 : f.map (algebraMap D (FractionRing D)) ∣
      g.map (algebraMap D (FractionRing D)) * h.map (algebraMap D (FractionRing D)) := by
    rw [← Polynomial.map_mul]
    exact (Polynomial.map_dvd_map _ hinj hm).mpr hgh
  rcases hK.dvd_or_dvd h1 with h2 | h2
  · exact Or.inl ((Polynomial.map_dvd_map _ hinj hm).mp h2)
  · exact Or.inr ((Polynomial.map_dvd_map _ hinj hm).mp h2)

end WeilConjectures.Etale
end

end
