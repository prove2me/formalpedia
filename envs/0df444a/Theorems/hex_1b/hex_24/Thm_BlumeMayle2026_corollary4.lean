-- Prove2me | Theorems.hex_1b.hex_24.Thm_BlumeMayle2026_corollary4
-- name    : BlumeMayle2026.corollary4
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:28:31.24185+00:00
-- url     : https://prove2.me/theorems/1b241e5b-f740-578b-9cad-292890888099
-- title:
--   Corollary 4: the case $h=320$
-- statement:
--   Let $n$ and $n+320$ each be a product of three distinct primes. Then (1) holds for $h=320$ iff $n=p(p+12)(p+18)$ with $p,p+2,p+8,p+12,p+18,p+20$ all prime.
-- source:
--   O. Blume and J. Mayle, Simultaneous jumps of the totient and sum-of-divisors functions at squarefree integers, arXiv:2612.11267v1 (2026), Corollary 4

import Definitions.hex_72.hex_93.Def_BlumeMayle2026_Defs
import Mathlib

namespace BlumeMayle2026

theorem corollary4 (n : ℕ) (hn : IsProdThreeDistinctPrimes n)
    (hnh : IsProdThreeDistinctPrimes (n + 320)) :
    Jump n 320 ↔ ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ (p + 8).Prime ∧ (p + 12).Prime ∧
      (p + 18).Prime ∧ (p + 20).Prime ∧ n = p * (p + 12) * (p + 18) := by sorry

end BlumeMayle2026
