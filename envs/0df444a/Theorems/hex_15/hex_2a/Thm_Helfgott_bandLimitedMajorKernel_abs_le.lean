-- Prove2me | Theorems.hex_15.hex_2a.Thm_Helfgott_bandLimitedMajorKernel_abs_le
-- name    : Helfgott.bandLimitedMajorKernel_abs_le
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-07T13:33:35.210337+00:00
-- url     : https://prove2.me/theorems/152a07fd-f1f0-5328-8c6d-b64e6c5edad7
-- title:
--   Pointwise bound for the band-limited major-arc kernel
-- statement:
--   The band-limited major-arc kernel $h_H(t)=\int_0^\infty h(t/y)F_H(y)\,\frac{dy}{y}$ satisfies $|h_H(t)|\le 12H/\pi$ for $H\ge 0$ and $t\ge 0$. The bound comes from splitting the $y$-integral at $t/2$: above it one uses $|h(t/y)|\le 6(t/y)^2$ and $|F_H(y)|\le H/\pi$ against an integrable $y^{-3}$ tail, below it $h(t/y)$ vanishes because $t/y\ge 2$ exceeds the support of $h$.
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/Helfgott/Decay.lean:  abs_hH_le

import Mathlib
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings

namespace Helfgott

theorem bandLimitedMajorKernel_abs_le {H : ℝ} (hH : 0 ≤ H) {t : ℝ} (ht : 0 ≤ t) :
    |bandLimitedMajorKernel H t| ≤ 12 * H / Real.pi := by sorry

end Helfgott
