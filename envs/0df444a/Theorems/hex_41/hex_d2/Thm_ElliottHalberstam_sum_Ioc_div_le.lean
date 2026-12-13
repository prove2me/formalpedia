-- Prove2me | Theorems.hex_41.hex_d2.Thm_ElliottHalberstam_sum_Ioc_div_le
-- name    : ElliottHalberstam.sum_Ioc_div_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:53:17.772241+00:00
-- url     : https://prove2.me/theorems/41d235c0-43da-5b98-91bd-0fd70bd557a6
-- title:
--   Partial summation against 1/d
-- statement:
--   Let $a : \mathbb N \to \mathbb R_{\ge 0}$ and $\alpha, \beta \ge 0$ with $\sum_{1 \le d \le r} a(d) \le \alpha + \beta r^2$ for every $r$. Then for $Q_1 \ge 1$ and every $R$,
--   $$\sum_{Q_1 < d \le R} \frac{a(d)}{d} \le \frac{2\alpha}{Q_1} + 2\beta R.$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ElliottHalberstam/ElliottHalberstam/BarbanDavenportHalberstam.lean#L234-L288

import Mathlib
import Definitions.hex_f9.hex_ec.Def_BDH_BarbanDavenportHalberstam

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.sum_Ioc_div_le (a : ℕ → ℝ) (ha : ∀ d, 0 ≤ a d) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hL : ∀ r : ℕ, ∑ d ∈ Icc 1 r, a d ≤ α + β * (r : ℝ) ^ 2) {Q₁ : ℕ} (hQ₁ : 1 ≤ Q₁) (R : ℕ) :
    ∑ d ∈ Ioc Q₁ R, a d / d ≤ 2 * α / Q₁ + 2 * β * R := by sorry
