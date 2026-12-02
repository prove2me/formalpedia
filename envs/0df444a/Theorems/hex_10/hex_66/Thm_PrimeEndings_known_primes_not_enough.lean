-- Prove2me | Theorems.hex_10.hex_66.Thm_PrimeEndings_known_primes_not_enough
-- name    : PrimeEndings.known_primes_not_enough
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T03:16:33.722638+00:00
-- url     : https://prove2.me/theorems/106624e4-6341-5dc5-ac3e-6e03bea9279c
-- title:
--   No finite list of primes is enough
-- statement:
--   For every $Y$ there is a composite $n>1$ with no prime factor $p\le Y$.
-- source:
--   mfala22ss, A window form of the sieve of Eratosthenes on the residues prime to ten, with a machine-checked proof (2026), https://github.com/mfala22ss/prime-endings, Lean file lean/Solution.lean, `known_primes_not_enough`

import Definitions.hex_5b.hex_45.Def_PrimeEndings_Defs
import Mathlib

open PrimeEndings

namespace PrimeEndings
theorem known_primes_not_enough (Y : ℕ) :
    ∃ n, 1 < n ∧ ¬ n.Prime ∧ ∀ p, p.Prime → p ≤ Y → ¬ p ∣ n := by sorry
end PrimeEndings
