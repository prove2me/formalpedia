-- Prove2me | Theorems.hex_04.hex_ba.Thm_ClassNumberFormula_sum_chi_at_prime_pow
-- name    : ClassNumberFormula.sum_chi_at_prime_pow
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T11:20:52.096956+00:00
-- url     : https://prove2.me/theorems/04bab769-a2e0-4df9-a2cc-91fb702fde9b
-- title:
--   Divisor sum of χ at a prime power is the truncated geometric sum
-- statement:
--   For a prime $p$ and $k\in\mathbb N$, the divisors of $p^k$ are exactly $\{1,p,\ldots,p^k\}$, so
--
--   $$
--   \sum_{d\mid p^k}\chi(d)=\sum_{j=0}^k\chi(p^j).
--   $$
--
--   **Formalization Note** Uses `Nat.divisors_prime_pow`.
-- source:
--   CNF e8; multiplicative arithmetic functions; hexagon:2611.01108v1

import Mathlib
open Finset

namespace ClassNumberFormula

theorem sum_chi_at_prime_pow {N : ℕ} (χ : DirichletCharacter ℂ N)
    (p : ℕ) (hp : p.Prime) (k : ℕ) :
    ∑ d ∈ (p ^ k).divisors, χ d = ∑ j ∈ Finset.range (k + 1), χ (p ^ j) := by sorry

end ClassNumberFormula
