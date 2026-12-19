-- Prove2me | Theorems.hex_17.hex_1a.Thm_LL_DecompF6565_theta_lt_of_le_hundred_million_block_F6565
-- name    : LL_DecompF6565.theta_lt_of_le_hundred_million_block_F6565
-- status  : Open
-- author  : @sthubbar
-- created : 2026-12-18T22:32:03.585065+00:00
-- url     : https://prove2.me/theorems/171a132e-f99a-5508-afac-2f5bcfdd147c
-- title:
--   $\theta(x)<x$ for $8\cdot10^7<x\le 10^8$
-- statement:
--   For every real number $x$ with $8\cdot10^7<x\le 10^8$, Chebyshev's function $\theta(x)=\sum_{p\le x,\ p\text{ prime}}\log p$ satisfies $\theta(x)<x$.
-- source:
--   J. B. Rosser and L. Schoenfeld, Illinois J. Math. 6, 1962, Theorem 18, range 8*10^7 < x <= 10^8

import Mathlib

open Real

namespace LL_DecompF6565
theorem theta_lt_of_le_hundred_million_block_F6565 (x : ℝ) (hx : 8 * (10 : ℝ) ^ 7 < x)
    (hx' : x ≤ 10 ^ 8) : Chebyshev.theta x < x := by sorry
end LL_DecompF6565
