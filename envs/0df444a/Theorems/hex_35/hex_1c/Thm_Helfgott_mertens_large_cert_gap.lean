-- Prove2me | Theorems.hex_35.hex_1c.Thm_Helfgott_mertens_large_cert_gap
-- name    : Helfgott.mertens_large_cert_gap
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T06:01:18.41372+00:00
-- url     : https://prove2.me/theorems/351cf9c2-2fa0-5211-8022-6b8e3992450c
-- title:
--   Mertens lower, large range 10^4<N: log(N+1)-log(3/sqrt2) <= sum Lambda(n)/n (asymptotic certificate)
-- statement:
--   The large-range Mertens lower bound **[H, (2.13)]**: for `N > 10^4`, $\log(N+1)-\log(3/\sqrt2)\le\sum_{n\le N}\Lambda(n)/n$. Proved by summation by parts from `X=10^4` using explicit Chebyshev-\psi lower bounds under PlattGRH (cf. Helfgott\'s `LambdaMu.lean`, `mertens_lower_nat`).

import Mathlib
open Finset
open scoped ArithmeticFunction.vonMangoldt

namespace Helfgott

theorem mertens_large_cert_gap {N : ℕ} (h : 10 ^ 4 < N) :
    Real.log (N + 1) - Real.log (3 / √(2 : ℝ)) ≤
      ∑ n ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℝ) / n := by sorry

end Helfgott
