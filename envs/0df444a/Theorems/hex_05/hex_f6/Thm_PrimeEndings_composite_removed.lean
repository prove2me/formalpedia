-- Prove2me | Theorems.hex_05.hex_f6.Thm_PrimeEndings_composite_removed
-- name    : PrimeEndings.composite_removed
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T06:05:17.147577+00:00
-- url     : https://prove2.me/theorems/05f68286-da8b-594f-ab85-a42884e2659a
-- title:
--   A composite whose least prime factor was picked up is crossed out
-- statement:
--   Let $n>5$ with $\gcd(n,10)=1$ and $n$ not prime. If the least prime factor of $n$ is at most $P$, then $n$ is not standing after the primes up to $P$ have been picked up (it is not `Alive P n`).
-- source:
--   mfala22ss, A window form of the sieve of Eratosthenes on the residues prime to ten, with a machine-checked proof (2026), https://github.com/mfala22ss/prime-endings, Lean file lean/Solution.lean, `composite_removed`

import Definitions.hex_5b.hex_45.Def_PrimeEndings_Defs
import Mathlib

open PrimeEndings

namespace PrimeEndings
theorem composite_removed (P n : ℕ) (h5 : 5 < n) (hc : Nat.Coprime n 10) (hnp : ¬ n.Prime)
    (hle : n.minFac ≤ P) : ¬ Alive P n := by sorry
end PrimeEndings
