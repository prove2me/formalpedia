-- Prove2me | Theorems.hex_39.hex_3a.Thm_BlumeMayle2026_prop11
-- name    : BlumeMayle2026.prop11
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:30:28.512264+00:00
-- url     : https://prove2.me/theorems/393a229d-c81e-5008-8cad-bfa9714bb32a
-- title:
--   Proposition 11: the three-prime configuration
-- statement:
--   If $h>0$ and $n$, $n+h$ are products of three distinct primes, then (1) holds iff the prime configuration of Theorem 3 exists. In this case $h=bcf$ and $b,c,d,e,f$ are all even.
-- source:
--   O. Blume and J. Mayle, Simultaneous jumps of the totient and sum-of-divisors functions at squarefree integers, arXiv:2612.11267v1 (2026), Proposition 11

import Definitions.hex_72.hex_93.Def_BlumeMayle2026_Defs
import Mathlib

namespace BlumeMayle2026

theorem prop11 (n h : ℕ) (hh : 0 < h) (hn : IsProdThreeDistinctPrimes n)
    (hnh : IsProdThreeDistinctPrimes (n + h)) :
    (Jump n h ↔ ∃ p b c d e f : ℕ, 0 < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧ d + e = b + c + f ∧
      d * e = b * c + b * f + c * f ∧ p.Prime ∧ (p + b).Prime ∧ (p + c).Prime ∧
      (p + d).Prime ∧ (p + e).Prime ∧ (p + f).Prime ∧ n = p * (p + d) * (p + e) ∧
      n + h = (p + b) * (p + c) * (p + f)) ∧
    (∀ p b c d e f : ℕ, 0 < b → b < c → c < d → d < e → e < f → d + e = b + c + f →
      d * e = b * c + b * f + c * f → p.Prime → (p + b).Prime → (p + c).Prime →
      (p + d).Prime → (p + e).Prime → (p + f).Prime → n = p * (p + d) * (p + e) →
      n + h = (p + b) * (p + c) * (p + f) →
      h = b * c * f ∧ Even b ∧ Even c ∧ Even d ∧ Even e ∧ Even f) := by sorry

end BlumeMayle2026
