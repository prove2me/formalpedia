-- Prove2me | Theorems.hex_0b.hex_f5.Thm_LL_DecompF6574_theta_lt_of_le_four_million
-- name    : LL_DecompF6574.theta_lt_of_le_four_million
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-12-12T20:53:31.798009+00:00
-- url     : https://prove2.me/theorems/0bf5c7a3-d011-5ce3-9cd5-bde4847ffd1d
-- title:
--   $\theta(x)<x$ for $2\cdot10^6<x\le 4\cdot10^6$
-- statement:
--   For every real number $x$ with $2\cdot10^6<x\le 4\cdot10^6$, Chebyshev's function $\theta(x)=\sum_{p\le x,\ p\text{ prime}}\log p$ satisfies $\theta(x)<x$.
-- source:
--   J. B. Rosser and L. Schoenfeld, Illinois J. Math. 6, 1962, Theorem 18, range 2*10^6 < x <= 4*10^6

import Mathlib

open Real

namespace LL_DecompF6574
theorem theta_lt_of_le_four_million (x : ℝ) (hx : 2 * (10 : ℝ) ^ 6 < x) (hx' : x ≤ 4 * (10 : ℝ) ^ 6) :
    Chebyshev.theta x < x := by sorry
end LL_DecompF6574
