-- Prove2me | solution 1 for Polynomial.truncation_isLocalRing
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:11:05.219673+00:00
-- url     : https://prove2.me/submissions/3c457ac1-f058-4498-8591-2e7de69874a3

import Mathlib
import Definitions.hex_39.hex_ff.Def_Polynomial_TruncationLocalizationEquiv

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `Polynomial.truncation_isLocalRing`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

universe u

namespace Polynomial

/-- $R[t]/(t^{n+1})$ is local -/
theorem _root_.solution (R : Type u) [CommRing R] [IsLocalRing R] (n : ℕ) :
    IsLocalRing (truncationRing R n) := by
  have nontrivialTruncation : Nontrivial (truncationRing R n) :=
    (truncationAugmentation R n).domain_nontrivial
  apply IsLocalRing.of_nonunits_add
  intro a b ha hb
  change ¬ IsUnit a at ha
  change ¬ IsUnit b at hb
  change ¬ IsUnit (a + b)
  have haR : truncationAugmentation R n a ∈ nonunits R :=
    fun hu ↦ ha ((truncation_isUnit_iff R n a).mpr hu)
  have hbR : truncationAugmentation R n b ∈ nonunits R :=
    fun hu ↦ hb ((truncation_isUnit_iff R n b).mpr hu)
  intro hab
  have hImage := (truncation_isUnit_iff R n (a + b)).mp hab
  rw [map_add] at hImage
  exact IsLocalRing.nonunits_add haR hbR hImage

end Polynomial
end

end
