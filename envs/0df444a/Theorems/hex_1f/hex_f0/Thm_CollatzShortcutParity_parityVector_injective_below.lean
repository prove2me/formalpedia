-- Prove2me | Theorems.hex_1f.hex_f0.Thm_CollatzShortcutParity_parityVector_injective_below
-- name    : CollatzShortcutParity.parityVector_injective_below
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-29T01:15:16.996009+00:00
-- url     : https://prove2.me/theorems/1ff005fa-3888-5c30-96ee-9861fcfeac4c
-- title:
--   Shortcut Collatz parity vectors are injective below $2^j$
-- statement:
--   Let $T(n)=n/2$ for even $n$ and $T(n)=(3n+1)/2$ for odd $n$. If $x,y<2^j$ and the parities of $T^i(x)$ and $T^i(y)$ agree for every $0\le i<j$, then $x=y$. Equivalently, the first $j$ parity bits of the shortcut Collatz trajectory determine the starting value modulo $2^j$. This is the classical lemma of Terras (1976) and Everett (1977).
-- source:
--   R. Terras, A stopping time problem on the positive integers, Acta Arith. 30 (1976) 241-252; C. J. Everett, Iteration of the number-theoretic function f(2n)=n, f(2n+1)=3n+2, Adv. Math. 25 (1977) 42-45.

import Mathlib
import Definitions.hex_22.hex_a9.Def_CollatzShortcutParity

namespace CollatzShortcutParity
theorem parityVector_injective_below (j x y : ℕ) (hx : x < 2 ^ j) (hy : y < 2 ^ j)
    (h : parityVector j x = parityVector j y) : x = y := by sorry
end CollatzShortcutParity
