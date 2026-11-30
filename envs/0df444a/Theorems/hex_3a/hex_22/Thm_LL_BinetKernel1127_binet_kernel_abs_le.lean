-- Prove2me | Theorems.hex_3a.hex_22.Thm_LL_BinetKernel1127_binet_kernel_abs_le
-- name    : LL_BinetKernel1127.binet_kernel_abs_le
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-11-27T12:26:07.193392+00:00
-- url     : https://prove2.me/theorems/3a2241e9-31ca-4056-bb50-60cf870dbf09
-- title:
--   The Binet kernel is enveloped by its first omitted Bernoulli term
-- statement:
--   For every real $x>0$, $\big|\frac1{e^x-1}-\frac1x+\frac12-\frac x{12}\big|\le\frac{x^3}{720}$.
-- source:
--   H. A. Helfgott, Major arcs for Goldbach's problem, arXiv:1305.2897, page 34, display (4.10), the kernel of Binet's formula DLMF 5.9.13.

import Mathlib

open Complex MeasureTheory Set

namespace LL_BinetKernel1127
theorem binet_kernel_abs_le (x : ℝ) (hx : 0 < x) :
    |1 / (Real.exp x - 1) - 1 / x + 1 / 2 - x / 12| ≤ x ^ 3 / 720 := by sorry
end LL_BinetKernel1127
