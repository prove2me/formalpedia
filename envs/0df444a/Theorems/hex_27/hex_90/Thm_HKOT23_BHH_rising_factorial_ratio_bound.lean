-- Prove2me | Theorems.hex_27.hex_90.Thm_HKOT23_BHH_rising_factorial_ratio_bound
-- name    : HKOT23.BHH.rising_factorial_ratio_bound
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T09:52:18.856338+00:00
-- url     : https://prove2.me/theorems/2790eda3-3522-5673-8c7c-beadf2cd5072
-- title:
--   A rising-factorial ratio is close to one
-- statement:
--   Let $D>0$ be real and let $r\in\mathbb N$ satisfy $r^2\le D$. Then
--   $$\frac{\prod_{j=0}^{r-1}(D+j)}{D^r}\le1+\frac{r^2}{D}.$$
--   The empty product for $r=0$ is one.
--
--   This scalar estimate bounds the normalization factor appearing in Haar permutation Gram rows.
-- source:
--   Local proved source: [Solutions/HKOT23BHHRisingFactorial.lean, lines 16–55](/home/krivi/internship/lean/Solutions/HKOT23BHHRisingFactorial.lean:16) (source module Solutions.HKOT23BHHRisingFactorial). Local scalar normalization bound used in the BHH16 permutation Gram row estimate; BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

import Mathlib
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.rising_factorial_ratio_bound (D : ℝ) (hD : 0 < D) (r : ℕ)
    (hr : (r:ℝ)^2 ≤ D) :
    (∏ j : Fin r,(D+((j:ℕ):ℝ)))/D^r ≤ 1+(r:ℝ)^2/D := by sorry
