-- Prove2me | Theorems.hex_1c.hex_ff.Thm_PrimeEndings_ZetaBridge_char_pow_four
-- name    : PrimeEndings.ZetaBridge.char_pow_four
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T17:27:37.621237+00:00
-- url     : https://prove2.me/theorems/1cff5c2f-fa86-51c2-aeb8-9964ee9f3c66
-- title:
--   Every character mod 10 sends a number ending in 1, 3, 7 or 9 to a fourth root of unity
-- statement:
--   Here $\chi$ is a Dirichlet character modulo $10$ with values in $\mathbb{C}$, evaluated at the residue of $n$ in $\mathbb{Z}/10\mathbb{Z}$.
--
--   For every $n$ with $\gcd(n,10)=1$,
--   $$
--   \chi(n)^{4}=1 .
--   $$
--
--   This is the character form of the last-digit fact that $n^{4}$ ends in $1$: since $\chi(n)^4=\chi(n^4)=\chi(1)$, every value of a character mod $10$ on the endings $1,3,7,9$ is one of $1,i,-1,-i$.
-- source:
--   Bridge between the accepted last-digit theorems PrimeEndings.Digits.* (pow_four_ending, primitive_roots_ten) and Dirichlet characters mod 10; classical: the unit group mod 10 is cyclic of order 4 (phi(10) = 4), see any text on Dirichlet characters, e.g. Apostol, Introduction to Analytic Number Theory, ch. 6

import Mathlib

namespace PrimeEndings.ZetaBridge
theorem char_pow_four (χ : DirichletCharacter ℂ 10) {n : ℕ} (hn : Nat.Coprime n 10) :
    χ (n : ZMod 10) ^ 4 = 1 := by sorry
end PrimeEndings.ZetaBridge
