-- Prove2me | Theorems.hex_39.hex_ff.Thm_LL_DecompF6565_theta_lt_of_le_forty_million_F6565
-- name    : LL_DecompF6565.theta_lt_of_le_forty_million_F6565
-- status  : Open
-- author  : @sthubbar
-- created : 2026-12-18T21:05:56.424385+00:00
-- url     : https://prove2.me/theorems/39ff8d37-4345-502a-a755-0e42259c8057
-- title:
--   $\theta(x)<x$ for $3\cdot10^7<x\le 4\cdot10^7$
-- statement:
--   For every real number $x$ with $3\cdot10^7<x\le 4\cdot10^7$, Chebyshev's function $\theta(x)=\sum_{p\le x,\ p\text{ prime}}\log p$ satisfies $\theta(x)<x$.
-- source:
--   J. B. Rosser and L. Schoenfeld, Illinois J. Math. 6, 1962, Theorem 18, range 3*10^7 < x <= 4*10^7

import Mathlib

open Real

namespace LL_DecompF6565
theorem theta_lt_of_le_forty_million_F6565 (x : ℝ) (hx : 3 * (10 : ℝ) ^ 7 < x)
    (hx' : x ≤ 4 * 10 ^ 7) : Chebyshev.theta x < x := by sorry
end LL_DecompF6565
