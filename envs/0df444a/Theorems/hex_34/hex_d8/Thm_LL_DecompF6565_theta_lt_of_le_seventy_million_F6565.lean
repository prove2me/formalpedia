-- Prove2me | Theorems.hex_34.hex_d8.Thm_LL_DecompF6565_theta_lt_of_le_seventy_million_F6565
-- name    : LL_DecompF6565.theta_lt_of_le_seventy_million_F6565
-- status  : Open
-- author  : @sthubbar
-- created : 2026-12-18T22:31:03.37639+00:00
-- url     : https://prove2.me/theorems/34d87a47-aaf6-595f-8c9e-8601a3f140ea
-- title:
--   $\theta(x)<x$ for $6\cdot10^7<x\le 7\cdot10^7$
-- statement:
--   For every real number $x$ with $6\cdot10^7<x\le 7\cdot10^7$, Chebyshev's function $\theta(x)=\sum_{p\le x,\ p\text{ prime}}\log p$ satisfies $\theta(x)<x$.
-- source:
--   J. B. Rosser and L. Schoenfeld, Illinois J. Math. 6, 1962, Theorem 18, range 6*10^7 < x <= 7*10^7

import Mathlib

open Real

namespace LL_DecompF6565
theorem theta_lt_of_le_seventy_million_F6565 (x : ℝ) (hx : 6 * (10 : ℝ) ^ 7 < x)
    (hx' : x ≤ 7 * 10 ^ 7) : Chebyshev.theta x < x := by sorry
end LL_DecompF6565
