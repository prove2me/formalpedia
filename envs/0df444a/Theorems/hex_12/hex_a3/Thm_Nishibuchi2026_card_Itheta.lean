-- Prove2me | Theorems.hex_12.hex_a3.Thm_Nishibuchi2026_card_Itheta
-- name    : Nishibuchi2026.card_Itheta
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:35:41.182331+00:00
-- url     : https://prove2.me/theorems/12a3c9c0-6c0a-59fb-82a1-bd97c7ed5ace
-- title:
--   K_n is Nn × Nn: |I_θ| = Nn when θ Nn is an integer
-- statement:
--   For θ ≤ 1 and θ m a natural number, the index set Iθ θ m has m elements.
-- source:
--   Y. Nishibuchi, Infinitude of non-Wall-Sun-Sun primes, arXiv:2612.24870 (2026), Section 2

import Definitions.hex_54.hex_5f.Def_Nishibuchi2026_Defs
import Mathlib

namespace Nishibuchi2026

open Finset

theorem card_Itheta (θ : ℚ) (hθ1 : θ ≤ 1) (m : ℕ) (hint : ∃ z : ℕ, θ * m = z) :
    (Iθ θ m).card = m := by
  sorry

end Nishibuchi2026
