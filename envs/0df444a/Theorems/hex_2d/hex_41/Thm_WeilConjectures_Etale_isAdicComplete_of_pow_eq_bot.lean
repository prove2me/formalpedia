-- Prove2me | Theorems.hex_2d.hex_41.Thm_WeilConjectures_Etale_isAdicComplete_of_pow_eq_bot
-- name    : WeilConjectures.Etale.isAdicComplete_of_pow_eq_bot
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:18.021757+00:00
-- url     : https://prove2.me/theorems/2d4124ab-f553-57fc-a296-b4bdde068f0b
-- title:
--   A nilpotent ideal is complete
-- statement:
--   If $I^k=0$, then $T$ is $I$-adically complete.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open Polynomial IsLocalRing
universe u

theorem WeilConjectures.Etale.isAdicComplete_of_pow_eq_bot {T : Type*} [CommRing T] (I : Ideal T) (k : ℕ)
    (hk : I ^ k = ⊥) : IsAdicComplete I T := by sorry
