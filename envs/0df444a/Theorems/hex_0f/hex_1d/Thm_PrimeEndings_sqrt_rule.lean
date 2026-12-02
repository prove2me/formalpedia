-- Prove2me | Theorems.hex_0f.hex_1d.Thm_PrimeEndings_sqrt_rule
-- name    : PrimeEndings.sqrt_rule
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T03:15:26.273082+00:00
-- url     : https://prove2.me/theorems/0f1d92d6-85fe-5e24-a9c9-e73a3e08ec4f
-- title:
--   Sieving up to the square root is enough
-- statement:
--   If $1<n\le x$ and no prime $p$ with $p^2\le x$ divides $n$, then $n$ is prime.
-- source:
--   mfala22ss, A window form of the sieve of Eratosthenes on the residues prime to ten, with a machine-checked proof (2026), https://github.com/mfala22ss/prime-endings, Lean file lean/Solution.lean, `sqrt_rule`

import Definitions.hex_5b.hex_45.Def_PrimeEndings_Defs
import Mathlib

open PrimeEndings

namespace PrimeEndings
theorem sqrt_rule (x n : ℕ) (hn : 1 < n) (hx : n ≤ x)
    (h : ∀ p, p.Prime → p * p ≤ x → ¬ p ∣ n) : n.Prime := by sorry
end PrimeEndings
