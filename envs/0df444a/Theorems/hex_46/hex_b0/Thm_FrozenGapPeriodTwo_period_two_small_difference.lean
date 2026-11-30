-- Prove2me | Theorems.hex_46.hex_b0.Thm_FrozenGapPeriodTwo_period_two_small_difference
-- name    : FrozenGapPeriodTwo.period_two_small_difference
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-29T02:47:19.253057+00:00
-- url     : https://prove2.me/theorems/46b009e4-49fe-539a-8cb8-8241fe9dff79
-- title:
--   Two equal-count blocks with intercept difference below D + A cannot close as XY
-- statement:
--   Let $F_1(x)=(2187x+189)/2048$ and $F_2(x)=(59049x+5103)/65536$. Let $X\ne Y$ be words over $\{1,2\}$ with the same letter counts $(U,V)$, so both composites have slope $A=3^{7U+10V}$ and denominator $D=2^{11U+16V}$, and assume $A<D$. Write $B_X=D\,F_X(0)$ and $B_Y=D\,F_Y(0)$ for the integer intercepts. If $|B_Y-B_X|<D+A$, then the composite along $XY$ has no integer fixed point. Proof: closure of $XY$ and, by rotation invariance, of $YX$ give $D^2-A^2\mid AB_X+DB_Y$ and $D^2-A^2\mid AB_Y+DB_X$; subtracting and cancelling $D-A$ yields $D+A\mid B_Y-B_X$, so $B_Y=B_X$ by the size hypothesis. But distinct equal-count words have distinct intercepts: at the first differing letter the difference has a unique lowest 2-adic term.
-- source:
--   Collatz frozen-gap project (private); rotation/interchange method after K. Knight, Discrete Math. 349 (2026), 114812, and rStation paper 4 v1 (Mahler), Lemma 2 and Corollary 1.

import Mathlib
import Definitions.hex_c9.hex_13.Def_FrozenGapBalancedWords

namespace FrozenGapPeriodTwo
open BalancedFrozenGap
theorem period_two_small_difference (X Y : List Bool)
    (hF : X.count false = Y.count false) (hT : X.count true = Y.count true)
    (hstrict : 3 ^ (7 * X.count false + 10 * X.count true) <
      2 ^ (11 * X.count false + 16 * X.count true))
    (hXY : X ≠ Y)
    (hsmall : Int.natAbs ((((2 : ℚ) ^ (11 * Y.count false + 16 * Y.count true)) * wordMap Y 0).num -
        (((2 : ℚ) ^ (11 * X.count false + 16 * X.count true)) * wordMap X 0).num) <
      2 ^ (11 * X.count false + 16 * X.count true) + 3 ^ (7 * X.count false + 10 * X.count true)) :
    ¬ ∃ z : ℤ, wordMap (X ++ Y) (z : ℚ) = z := by sorry
end FrozenGapPeriodTwo
