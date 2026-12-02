-- Prove2me | Theorems.hex_25.hex_54.Thm_PrimeEndings_window_sieve
-- name    : PrimeEndings.window_sieve
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T03:16:10.801028+00:00
-- url     : https://prove2.me/theorems/25541700-fc3d-5d3b-b8a3-af0c35fea0ca
-- title:
--   The window sieve keeps exactly the primes
-- statement:
--   For all $a,b,n$: $n\in[a,b]$, $n>5$, $\gcd(n,10)=1$ and $n$ not crossed out $\iff$ $n$ is prime with $\max(a,6)\le n\le b$.
-- source:
--   mfala22ss, A window form of the sieve of Eratosthenes on the residues prime to ten, with a machine-checked proof (2026), https://github.com/mfala22ss/prime-endings, Lean file lean/Solution.lean, `window_sieve`

import Definitions.hex_5b.hex_45.Def_PrimeEndings_Defs
import Mathlib

open PrimeEndings

namespace PrimeEndings
theorem window_sieve (a b n : ℕ) :
    (a ≤ n ∧ n ≤ b ∧ 5 < n ∧ Nat.Coprime n 10 ∧ ¬ CrossedOut a b n) ↔
      (n.Prime ∧ max a 6 ≤ n ∧ n ≤ b) := by sorry
end PrimeEndings
