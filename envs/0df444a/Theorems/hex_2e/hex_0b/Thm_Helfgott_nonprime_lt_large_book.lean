-- Prove2me | Theorems.hex_2e.hex_0b.Thm_Helfgott_nonprime_lt_large_book
-- name    : Helfgott.nonprime_lt_large_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T07:50:20.132384+00:00
-- url     : https://prove2.me/theorems/2e0bd940-3b08-5770-b779-3c29ee1c241b
-- title:
--   Helfgott.nonprime_lt_large_book
-- statement:
--   For every real $y \ge 10^{12}$, the sum of the von Mangoldt function over the integers $1 \le n \le \lfloor y\rfloor$ that are not prime is less than $1.4262\sqrt{y}$. This is the large-$y$ half of [RS62, Thm. 13] for $\psi(y)-\theta(y)$, obtained in the book from (2.15) together with the explicit bound $\psi(x) \le 1.03883\,x$ for $x \ge 10^{6}$ (Rosser-Schoenfeld explicit formulas).

import Mathlib

open Finset
open scoped ArithmeticFunction.vonMangoldt

namespace Helfgott

theorem nonprime_lt_large_book (y : ℝ) (hy : 10 ^ 12 ≤ y) :
    ∑ n ∈ Icc 1 ⌊y⌋₊, (if n.Prime then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) <
      1.4262 * Real.sqrt y := by sorry

end Helfgott
