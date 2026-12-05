-- Prove2me | solution 1 for Polynomial.truncation_maximalIdeal_eq_comap
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:44:14.753697+00:00
-- url     : https://prove2.me/submissions/a5c0a21c-40ab-43a8-ac66-a5e3b0aa68eb

import Mathlib
import Definitions.hex_39.hex_ff.Def_Polynomial_TruncationLocalizationEquiv
import Theorems.hex_d1.hex_17.Thm_Polynomial_truncation_isLocalRing

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `Polynomial.truncation_maximalIdeal_eq_comap`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

universe u

namespace Polynomial

/-- The maximal ideal of $R[t]/(t^{n+1})$ as a preimage -/
theorem _root_.solution
    (R : Type u) [CommRing R] [IsLocalRing R] (n : ℕ) :
    letI _localTruncation : IsLocalRing (truncationRing R n) := truncation_isLocalRing R n
    IsLocalRing.maximalIdeal (truncationRing R n) =
      (IsLocalRing.maximalIdeal R).comap (truncationAugmentation R n) := by
  apply Ideal.ext
  intro z
  change (¬ IsUnit z) ↔ ¬ IsUnit (truncationAugmentation R n z)
  exact not_congr (truncation_isUnit_iff R n z)

end Polynomial
end

end
