-- Prove2me | Theorems.hex_2c.hex_51.Thm_PadicIntegralTails_double_denominator_cubic_tail
-- name    : PadicIntegralTails.double_denominator_cubic_tail
-- status  : Proved
-- author  : @studer
-- created : 2026-12-12T19:13:05.676496+00:00
-- url     : https://prove2.me/theorems/2c51dba1-b43b-5c1e-ba24-b13b4a59f739
-- title:
--   A cubic tail estimate for p-adic series with integration denominators
-- statement:
--   Let $p\ge5$ be prime, and let $a_{nk}$ be elements of $\mathbb Q_p$ with $|a_{nk}|_p\le1$. For $|t|_p\le1$, the series
--   $$\sum_{n=3}^{\infty}\left(\sum_{k=1}^{n-1}a_{nk}\frac{p^n}{nk}\right)t^n$$
--   converges, and its sum has $p$-adic norm at most $p^{-3}$.
-- source:
--   The general denominator and analytic-tail estimate behind the integration step in Lean handoff P21. The proof uses Mathlib’s p-adic norm and summability in complete nonarchimedean groups.

import Mathlib
open scoped BigOperators
open Finset

theorem PadicIntegralTails.double_denominator_cubic_tail (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (a : ℕ → ℕ → ℚ_[p])
    (ha : ∀ n k, ‖a n k‖ ≤ 1) (t : ℚ_[p]) (ht : ‖t‖ ≤ 1) :
    let term : ℕ → ℚ_[p] := fun n =>
      (∑ k ∈ Ico 1 (n + 3), a (n + 3) k *
        ((p : ℚ_[p]) ^ (n + 3) / (((n + 3 : ℕ) : ℚ_[p]) * k))) * t ^ (n + 3)
    Summable term ∧ ‖∑' n, term n‖ ≤ (p : ℝ) ^ (-3 : ℤ) := by sorry
