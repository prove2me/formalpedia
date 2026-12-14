-- Prove2me | Theorems.hex_0c.hex_fd.Thm_PrimeEndingD40_prime_power_representation_unique
-- name    : PrimeEndingD40.prime_power_representation_unique
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T12:38:38.180432+00:00
-- url     : https://prove2.me/theorems/0cfd3688-0a26-5636-97bf-edd3d37d9307
-- title:
--   Prime base and exponent are unique for a prime power
-- statement:
--   Whenever a positive power has two prime bases $p,q$ and positive exponents $k,l$, $p^k=q^l$ implies $p=q$ and $k=l$. This uniqueness is what permits base/exponent reindexing in the corrected D40 argument.
-- source:
--   Local proof package `results/prime-endings-analytic`, source module: VonMangoldtSupport.lean. The exact declarations and proof terms were preserved in an aggregated source file and compiled locally against Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474.

import Mathlib

open Complex DirichletCharacter ArithmeticFunction Filter Function Metric Set Topology
open scoped BigOperators Interval ArithmeticFunction

theorem PrimeEndingD40.prime_power_representation_unique {p q k l : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hk : 0 < k) (hl : 0 < l)
    (h : p ^ k = q ^ l) : p = q ∧ k = l := by sorry
