-- Prove2me | solution 1 for WeilConjectures.Etale.eq_of_le_of_height_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:20:57.847428+00:00
-- url     : https://prove2.me/submissions/2351fbf6-9214-4e39-af36-a781fa47c793

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.eq_of_le_of_height_eq_one`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open IsLocalRing

namespace WeilConjectures.Etale

/-- A nonzero prime inside a height one prime equals it -/
theorem _root_.solution {A : Type} [CommRing A] [IsDomain A] {q p : Ideal A}
    [q.IsPrime] [p.IsPrime] (hq : q ≠ ⊥) (hle : q ≤ p) (hp : p.height = 1) : q = p := by
  by_contra hne
  have hlt : q < p := lt_of_le_of_ne hle hne
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  have h0 : q.height ≠ 0 := fun h ↦ hq (Ideal.height_eq_zero_iff_eq_bot.mp h)
  rw [hp] at h1
  have : q.height ≤ 0 := by
    have h2 : q.height + 1 ≤ 0 + 1 := by simpa using h1
    exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp h2
  exact h0 (nonpos_iff_eq_zero.mp this)

end WeilConjectures.Etale
end

end
