-- Prove2me | Theorems.hex_0e.hex_63.Thm_PrimeEndings_Digits_cofactor_last_digits
-- name    : PrimeEndings.Digits.cofactor_last_digits
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T12:44:34.30338+00:00
-- url     : https://prove2.me/theorems/0e633315-a043-5a5d-8855-138b5ba5f7ce
-- title:
--   The last j digits of the cofactor are forced
-- statement:
--   Let $p$ be a natural number with $\gcd(p,10)=1$ and let $j\ge 0$. For all $m,m'$,
--   $$
--   pm\equiv pm' \pmod{10^{j}}\ \Longrightarrow\ m\equiv m' \pmod{10^{j}} .
--   $$
--
--   Thus the last $j$ digits of $n=pm$ determine the last $j$ digits of the cofactor $m$. For example every multiple of $3$ ending in $87$ is $3\cdot m$ with $m$ ending in $29$ (as in $3\cdot 429=1287$).
-- source:
--   mfala22ss, notes on prime endings 1, 3, 7, 9 (2026), building on the last-digit sieve of https://github.com/mfala22ss/prime-endings (lean/Solution.lean) and the proved theorem PrimeEndings.survives_iff; classical arithmetic modulo 10 (Euler's theorem, phi(10) = 4)

import Definitions.hex_5b.hex_45.Def_PrimeEndings_Defs
import Mathlib

open PrimeEndings

namespace PrimeEndings.Digits
theorem cofactor_last_digits {p : ℕ} (hp : Nat.Coprime p 10) (j : ℕ) {m m' : ℕ}
    (h : p * m ≡ p * m' [MOD 10 ^ j]) : m ≡ m' [MOD 10 ^ j] := by sorry
end PrimeEndings.Digits
