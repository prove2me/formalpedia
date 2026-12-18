-- Prove2me | Theorems.hex_09.hex_3d.Thm_Helfgott_sum_vonMangoldt_le_a14_book
-- name    : Helfgott.sum_vonMangoldt_le_a14_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T10:57:42.124108+00:00
-- url     : https://prove2.me/theorems/093d0e33-f357-5ae1-bec5-20afb234d1a9
-- title:
--   Helfgott.sum_vonMangoldt_le_a14_book
-- statement:
--   Upper bound $\sum_{n\le y}\Lambda(n)\le 1.0004\,y$ for all $y\ge 2.5\cdot10^7$ (Helfgott (2.14)), an explicit-Formula/numerics input.

import Mathlib
open Finset Real
open ArithmeticFunction (vonMangoldt)
open scoped ArithmeticFunction.vonMangoldt

namespace Helfgott

/-- **[H, (2.14)]**: `∑_{n ≤ y} Λ(n) ≤ 1.0004 y` for `y ≥ 2.5·10⁷`. -/
theorem sum_vonMangoldt_le_a14_book :
    ∀ y : ℝ, 2.5e7 ≤ y →
      ∑ n ∈ Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) ≤ 1.0004 * y := by sorry

end Helfgott
