-- Prove2me | Theorems.hex_34.hex_a7.Thm_LL_DecompF6574_theta_lt_of_le_two_million
-- name    : LL_DecompF6574.theta_lt_of_le_two_million
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-12-12T12:54:11.392998+00:00
-- url     : https://prove2.me/theorems/34a73a3e-1362-5946-973f-6d2b7daf19e0
-- title:
--   $\theta(x)<x$ for $10^6<x\le 2\cdot10^6$
-- statement:
--   For every real number $x$ with $10^6<x\le 2\cdot10^6$, Chebyshev's function $\theta(x)=\sum_{p\le x,\ p\text{ prime}}\log p$ satisfies $\theta(x)<x$.
-- source:
--   J. B. Rosser and L. Schoenfeld, Illinois J. Math. 6, 1962, Theorem 18, range 10^6 < x <= 2*10^6

import Mathlib

open Real

namespace LL_DecompF6574
theorem theta_lt_of_le_two_million (x : ℝ) (hx : (10 : ℝ) ^ 6 < x) (hx' : x ≤ 2 * (10 : ℝ) ^ 6) :
    Chebyshev.theta x < x := by sorry
end LL_DecompF6574
