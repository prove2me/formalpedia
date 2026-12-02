-- Prove2me | Theorems.hex_14.hex_ca.Thm_PrimeEndings_prime_mod210
-- name    : PrimeEndings.prime_mod210
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T03:13:44.740796+00:00
-- url     : https://prove2.me/theorems/14cab5d3-c1f3-5d75-bc34-1e07018a4129
-- title:
--   The mod-210 wheel loses no prime
-- statement:
--   Every prime $p>7$ is coprime to $210=2\cdot3\cdot5\cdot7$.
-- source:
--   mfala22ss, A window form of the sieve of Eratosthenes on the residues prime to ten, with a machine-checked proof (2026), https://github.com/mfala22ss/prime-endings, Lean file lean/Solution.lean, new item (mod-210 wheel), complementing `prime_mod30`

import Definitions.hex_5b.hex_45.Def_PrimeEndings_Defs
import Mathlib

open PrimeEndings

namespace PrimeEndings
theorem prime_mod210 (p : ℕ) (hp : p.Prime) (h7 : 7 < p) : Nat.Coprime p 210 := by sorry
end PrimeEndings
