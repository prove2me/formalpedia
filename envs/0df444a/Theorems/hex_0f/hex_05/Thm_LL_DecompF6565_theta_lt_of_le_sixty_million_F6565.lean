-- Prove2me | Theorems.hex_0f.hex_05.Thm_LL_DecompF6565_theta_lt_of_le_sixty_million_F6565
-- name    : LL_DecompF6565.theta_lt_of_le_sixty_million_F6565
-- status  : Open
-- author  : @sthubbar
-- created : 2026-12-18T21:07:55.712958+00:00
-- url     : https://prove2.me/theorems/0f05c682-e275-55b1-9446-d6acfe5ac080
-- title:
--   $\theta(x)<x$ for $5\cdot10^7<x\le 6\cdot10^7$
-- statement:
--   For every real number $x$ with $5\cdot10^7<x\le 6\cdot10^7$, Chebyshev's function $\theta(x)=\sum_{p\le x,\ p\text{ prime}}\log p$ satisfies $\theta(x)<x$.
-- source:
--   J. B. Rosser and L. Schoenfeld, Illinois J. Math. 6, 1962, Theorem 18, range 5*10^7 < x <= 6*10^7

import Mathlib

open Real

namespace LL_DecompF6565
theorem theta_lt_of_le_sixty_million_F6565 (x : ℝ) (hx : 5 * (10 : ℝ) ^ 7 < x)
    (hx' : x ≤ 6 * 10 ^ 7) : Chebyshev.theta x < x := by sorry
end LL_DecompF6565
