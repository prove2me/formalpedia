-- Prove2me | Theorems.hex_2f.hex_56.Thm_LefebvreVariations_zeta5_not_rational_denominator_le_10000
-- name    : LefebvreVariations.zeta5_not_rational_denominator_le_10000
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:18:42.189387+00:00
-- url     : https://prove2.me/theorems/2f56e8f8-274a-476b-a663-ac7636dbd3e9
-- title:
--   Lefebvre's variations, No. 294 — on a theme by Apéry: the value zeta(5) is not a rational number with denominator at most 10000
-- statement:
--   $\zeta(5)$ is not equal to any rational number $a/b$ with denominator $1\le b\le 10000$:
--   $$\zeta(5)\neq \frac ab\qquad (a\in\mathbb{Z},\ 1\le b\le 10^4).$$
--
--   Whether $\zeta(5)$ is irrational is open (Apéry proved it for $\zeta(3)$, Ball-Rivoal and Zudilin only for some odd values). The statement is the first quantitative step toward it: the continued fraction of $\zeta(5)=1.03692775514337\ldots=[1;27,12,1,1,15,1,5,\dots]$ has convergent denominators $1,27,325,352,677,10507,\dots$, so the nearest rational with denominator at most $10^4$ is $702/677$, at distance about $10^{-7}$.
--
--   **Formalization Note** $\zeta(5)$ is `(riemannZeta 5).re`, as in the parent; $a/b$ is the real quotient of integers with $b>0$. A proof needs only a rigorous enclosure of $\zeta(5)$ to about $10^{-9}$.
--
--   **Why this is a variation.** Variation of the open platform problem zeta5_irrational. A rational ζ(5) would have some denominator; this rules out denominators up to 10^4, a first quantitative special case. It is a partial result in the direction of the parent (a finite case of the irrationality statement, not a proof of it), and finitely checkable by an interval enclosure of ζ(5).
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   Parent: the open irrationality of zeta(5) (Apery constant context: R. Apery 1979 for zeta(3); T. Rivoal 2000 and K. Ball-T. Rivoal 2001, infinitely many odd zeta values irrational; W. Zudilin 2001, one of zeta(5),...,zeta(21) irrational; cited from memory). The continued fraction and the bound were computed independently in python with 80-digit Euler-Maclaurin summation. The statement follows the platform theorem zeta5_irrational.

import Mathlib

set_option autoImplicit false

namespace LefebvreVariations
theorem zeta5_not_rational_denominator_le_10000 (a b : ℤ) (hb : 0 < b) (h : b ≤ 10000) :
    (riemannZeta 5).re ≠ (a : ℝ) / b := by sorry
end LefebvreVariations
