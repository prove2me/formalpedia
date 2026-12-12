-- Prove2me | Theorems.hex_44.hex_8e.Thm_Helfgott_psi_lt_700_book
-- name    : Helfgott.psi_lt_700_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T03:33:04.214822+00:00
-- url     : https://prove2.me/theorems/448e0f6e-a895-573b-a863-addf470cfd82
-- title:
--   Kernel-checked psi bound for n <= 700
-- statement:
--   Kernel-checked Chebyshev bound: for 1 <= n <= 700, sum_{m<=n} Lambda(m) < 1.03883 n. Verified by an explicit rational-arithmetic computation.
-- source:
--   calr3/ternary-goldbach Prelim/SmallPsi700.lean.

import Mathlib

open Finset
open scoped ArithmeticFunction.vonMangoldt

namespace Helfgott

theorem psi_lt_700_book {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 700) :
    ∑ m ∈ Icc 1 n, (ArithmeticFunction.vonMangoldt m : ℝ) < 1.03883 * n := by sorry

end Helfgott
