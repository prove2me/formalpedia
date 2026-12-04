-- Prove2me | Theorems.hex_32.hex_fc.Thm_PrimeEndings_Digits_survives_iff_ending_sieve
-- name    : PrimeEndings.Digits.survives_iff_ending_sieve
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T12:44:23.824115+00:00
-- url     : https://prove2.me/theorems/32fc3a85-d774-51db-93eb-1716d624bdfe
-- title:
--   The sieve on the 40% needs only one multiplier digit per prime
-- statement:
--   Recall that $n$ survives the last-digit sieve, $\mathrm{Survives}(n)$, when $n>5$, $n$ ends in $1,3,7$ or $9$, and no prime $p$ with $p^{2}\le n$ divides $n$. Then
--
--   $$
--   \mathrm{Survives}(n)\iff n>5,\ \gcd(n,10)=1,\ \text{and there are no prime } p \text{ and } k \text{ with } p^{2}\le n,\ k\equiv (n \bmod 10)\,p^{3}\!\!\pmod{10},\ pk=n .
--   $$
--
--   So when the sieve from a prime $p$ is restricted to the numbers ending in one digit $d$, it only has to cross out the multiples $pk$ with $k$ ending in the single digit $d\,p^{3}\bmod 10$: one multiplier class out of four.
-- source:
--   mfala22ss, notes on prime endings 1, 3, 7, 9 (2026), building on the last-digit sieve of https://github.com/mfala22ss/prime-endings (lean/Solution.lean) and the proved theorem PrimeEndings.survives_iff; classical arithmetic modulo 10 (Euler's theorem, phi(10) = 4)

import Definitions.hex_5b.hex_45.Def_PrimeEndings_Defs
import Mathlib

open PrimeEndings

namespace PrimeEndings.Digits
theorem survives_iff_ending_sieve (n : ℕ) :
    Survives n ↔ 5 < n ∧ Nat.Coprime n 10 ∧
      ∀ p k, p.Prime → p * p ≤ n → k % 10 = (n % 10) * p ^ 3 % 10 → p * k ≠ n := by sorry
end PrimeEndings.Digits
