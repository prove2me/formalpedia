-- Prove2me | Theorems.hex_2a.hex_7f.Thm_Gambini2026_val_k_two
-- name    : Gambini2026.val_k_two
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T02:27:23.18988+00:00
-- url     : https://prove2.me/theorems/2a7f978f-e880-525c-a5f2-017858822212
-- title:
--   The case k = 2: v_p(s(a p^n, a p^n - 2)) = n
-- statement:
--   For a prime p >= 5, a >= 1 prime to p and n >= 1, v_p(s(a p^n, a p^n - 2)) = n.
-- source:
--   A. Gambini, Counterexamples to valuation formulas for Stirling numbers of the first kind, arXiv:2612.21939 (2026), Section 3

import Definitions.hex_de.hex_ec.Def_Gambini2026_Defs
import Mathlib

namespace Gambini2026

theorem val_k_two (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (a n : ℕ) (ha : 1 ≤ a) (hpa : ¬ p ∣ a)
    (hn : 1 ≤ n) : padicValNat p (Nat.stirlingFirst (a * p ^ n) (a * p ^ n - 2)) = n := by
  sorry

end Gambini2026
