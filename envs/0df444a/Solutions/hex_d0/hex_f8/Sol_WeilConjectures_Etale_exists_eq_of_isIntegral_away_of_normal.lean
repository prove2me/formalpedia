-- Prove2me | solution 1 for WeilConjectures.Etale.exists_eq_of_isIntegral_away_of_normal
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:38.965151+00:00
-- url     : https://prove2.me/submissions/bd6900ed-9bed-491c-a87a-2c73a43ab449

import Mathlib
import Theorems.hex_35.hex_7c.Thm_WeilConjectures_Etale_exists_eq_of_isIntegral_localization_of_normal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_eq_of_isIntegral_away_of_normal`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

namespace WeilConjectures.Etale

/-- A ring with normal local rings is integrally closed in $T[1/y]$ -/
theorem _root_.solution {T Ty : Type} [CommRing T] [CommRing Ty]
    [Algebra T Ty] (y : T) [IsLocalization.Away y Ty] (hy : y ∈ nonZeroDivisors T)
    (hnorm : ∀ (P : Ideal T) [P.IsMaximal],
      IsDomain (Localization.AtPrime P) ∧ IsIntegrallyClosed (Localization.AtPrime P))
    (x : Ty) (hx : IsIntegral T x) : ∃ t : T, algebraMap T Ty t = x := by
  exact exists_eq_of_isIntegral_localization_of_normal (Submonoid.powers y)
    ((Submonoid.powers_le).mpr hy) hnorm x hx

end WeilConjectures.Etale
end

end
