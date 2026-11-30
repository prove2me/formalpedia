-- Prove2me | Theorems.hex_0f.hex_8d.Thm_LL_GaussTail70_1127_s2g8_maj_tail
-- name    : LL_GaussTail70_1127.s2g8_maj_tail
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-11-27T12:26:47.887806+00:00
-- url     : https://prove2.me/theorems/0f8d3d07-2696-48c2-beb3-021d22e31687
-- title:
--   The majorant series has tail at most $10^{-3}$ after seventy terms
-- statement:
--   With $a_n=\frac{(3\pi/2)^n}{n!}\,2^{n/2-3/4}\,\Gamma\!\big(\tfrac n2+\tfrac14\big)$, one has $\sum_{n\ge0}a_{n+70}\le\frac1{1000}$, the sum being the unconditional sum of the shifted series.
-- source:
--   H. A. Helfgott, Major arcs for Goldbach's problem, arXiv:1305.2897, section 4, the truncation of the power series in the twist parameter.

import Mathlib

open Real

namespace LL_GaussTail70_1127
theorem s2g8_maj_tail :
    ∑' n : ℕ, (3 * π / 2) ^ (n + 70) / ((n + 70).factorial : ℝ) *
        ((2 : ℝ) ^ (((n + 70 : ℕ) : ℝ) / 2 - 3 / 4) * Real.Gamma (((n + 70 : ℕ) : ℝ) / 2 + 1 / 4)) ≤
      1 / 1000 := by sorry
end LL_GaussTail70_1127
