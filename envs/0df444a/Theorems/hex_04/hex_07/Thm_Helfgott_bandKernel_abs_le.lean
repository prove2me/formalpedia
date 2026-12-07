-- Prove2me | Theorems.hex_04.hex_07.Thm_Helfgott_bandKernel_abs_le
-- name    : Helfgott.bandKernel_abs_le
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-07T13:30:31.87352+00:00
-- url     : https://prove2.me/theorems/0407764e-2b1d-5576-a5a9-31212e3ede55
-- title:
--   Pointwise bound for the band-limiting kernel
-- statement:
--   The band-limiting kernel $F_H(y)=\sin(H\log y)/(\pi\log y)$, written as $\frac{H}{\pi}\operatorname{sinc}(H\log y)$, satisfies $|F_H(y)|\le H/\pi$ for every real $y$ whenever $H\ge 0$: the sinc factor is bounded by one in absolute value.
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/Helfgott/Decay.lean:  abs_F_le

import Mathlib
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings

namespace Helfgott

theorem bandKernel_abs_le {H : ℝ} (hH : 0 ≤ H) (y : ℝ) :
    |bandKernel H y| ≤ H / Real.pi := by sorry

end Helfgott
