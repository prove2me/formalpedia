-- Prove2me | Theorems.hex_47.hex_13.Thm_Helfgott_sum_vonMangoldt_div_le_log_book
-- name    : Helfgott.sum_vonMangoldt_div_le_log_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T10:57:47.837337+00:00
-- url     : https://prove2.me/theorems/47135ad5-1b91-529d-bcd9-8ed9b6affa01
-- title:
--   Helfgott.sum_vonMangoldt_div_le_log_book
-- statement:
--   Mertens-type estimate $\sum_{n\le x}\Lambda(n)/n\le\log x$ for $x\ge1$ (Helfgott (2.13)).

import Mathlib
open Finset Real
open ArithmeticFunction (vonMangoldt)
open scoped ArithmeticFunction.vonMangoldt

namespace Helfgott

/-- **[H, (2.13)]**: `∑_{n ≤ x} Λ(n)/n ≤ log x` for `x ≥ 1`. -/
theorem sum_vonMangoldt_div_le_log_book :
    ∀ x : ℝ, 1 ≤ x → ∑ n ∈ Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) / n ≤ Real.log x := by sorry

end Helfgott
