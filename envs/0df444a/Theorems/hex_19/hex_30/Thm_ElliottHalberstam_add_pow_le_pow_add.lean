-- Prove2me | Theorems.hex_19.hex_30.Thm_ElliottHalberstam_add_pow_le_pow_add
-- name    : ElliottHalberstam.add_pow_le_pow_add
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:29:36.429724+00:00
-- url     : https://prove2.me/theorems/1930f01b-8ff2-5bd7-bd90-8717eae23d74
-- title:
--   (b + u)^k ≤ b^k + u·k·(b + u)^{k−1}
-- statement:
--   For all natural numbers $b, u, k$,
--   $$(b + u)^k \le b^k + u\,k\,(b + u)^{k-1}$$
--   (with $k - 1$ truncated at $0$).
--
--   _Role:_ an elementary inequality bounding differences of $k$-th powers.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/PowerClasses.lean#L94-L110

import Mathlib

open Finset

theorem ElliottHalberstam.add_pow_le_pow_add (b u k : ℕ) : (b + u) ^ k ≤ b ^ k + u * k * (b + u) ^ (k - 1) := by sorry
