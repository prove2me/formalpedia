-- Prove2me | Theorems.hex_23.hex_62.Thm_PrimeEndings_Digits_factor_endings
-- name    : PrimeEndings.Digits.factor_endings
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T12:44:21.539563+00:00
-- url     : https://prove2.me/theorems/2362f8b0-dd77-5d00-a54a-d92d2a8aff7d
-- title:
--   Which last digits can multiply to a number ending in 1, 3, 7 or 9
-- statement:
--   Let $a,b$ be natural numbers with $\gcd(ab,10)=1$. Then the last digits $(a \bmod 10,\ b \bmod 10)$ are one of the following pairs, according to the last digit of $ab$:
--
--   1. $ab$ ends in $1$: $(1,1),(3,7),(7,3),(9,9)$;
--   2. $ab$ ends in $3$: $(1,3),(3,1),(7,9),(9,7)$;
--   3. $ab$ ends in $7$: $(1,7),(7,1),(3,9),(9,3)$;
--   4. $ab$ ends in $9$: $(1,9),(9,1),(3,3),(7,7)$.
--
--   The table shows which endings can combine into a given ending; in each row a fixed ending of $a$ has exactly one partner ending for $b$.
-- source:
--   mfala22ss, notes on prime endings 1, 3, 7, 9 (2026), building on the last-digit sieve of https://github.com/mfala22ss/prime-endings (lean/Solution.lean) and the proved theorem PrimeEndings.survives_iff; classical arithmetic modulo 10 (Euler's theorem, phi(10) = 4)

import Definitions.hex_5b.hex_45.Def_PrimeEndings_Defs
import Mathlib

open PrimeEndings

namespace PrimeEndings.Digits
theorem factor_endings (a b : ℕ) (h : Nat.Coprime (a * b) 10) :
    ((a * b) % 10 = 1 → (a % 10 = 1 ∧ b % 10 = 1) ∨ (a % 10 = 3 ∧ b % 10 = 7) ∨
        (a % 10 = 7 ∧ b % 10 = 3) ∨ (a % 10 = 9 ∧ b % 10 = 9)) ∧
    ((a * b) % 10 = 3 → (a % 10 = 1 ∧ b % 10 = 3) ∨ (a % 10 = 3 ∧ b % 10 = 1) ∨
        (a % 10 = 7 ∧ b % 10 = 9) ∨ (a % 10 = 9 ∧ b % 10 = 7)) ∧
    ((a * b) % 10 = 7 → (a % 10 = 1 ∧ b % 10 = 7) ∨ (a % 10 = 7 ∧ b % 10 = 1) ∨
        (a % 10 = 3 ∧ b % 10 = 9) ∨ (a % 10 = 9 ∧ b % 10 = 3)) ∧
    ((a * b) % 10 = 9 → (a % 10 = 1 ∧ b % 10 = 9) ∨ (a % 10 = 9 ∧ b % 10 = 1) ∨
        (a % 10 = 3 ∧ b % 10 = 3) ∨ (a % 10 = 7 ∧ b % 10 = 7)) := by sorry
end PrimeEndings.Digits
