-- Prove2me | Theorems.hex_21.hex_b8.Thm_PiPower_large_prime_of_good_approximation
-- name    : PiPower.large_prime_of_good_approximation
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T10:59:57.621533+00:00
-- url     : https://prove2.me/theorems/21b85fd9-bdb6-58c7-b14b-b416b6681157
-- title:
--   Large prime factors at inverse-square accuracy
-- statement:
--   For every bound $B$, a sufficiently large denominator $q$ admitting an approximation to $\pi$ with error at most $q^{-2}$ has a prime factor exceeding $B$.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/Main.lean#L71-L75

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
open Filter
open scoped Topology BigOperators
open PiNormality PiPower

theorem PiPower.large_prime_of_good_approximation (B : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      |Real.pi - (p : ℝ) / q| ≤ (q : ℝ) ^ (-(2 : ℝ)) →
      ∃ r ∈ q.primeFactors, B < r := by sorry
