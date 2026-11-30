-- Prove2me | Theorems.hex_2e.hex_f7.Thm_LL_DigammaBinet32_1128_digamma_binet_three_halves_le
-- name    : LL_DigammaBinet32_1128.digamma_binet_three_halves_le
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-11-28T07:19:52.207751+00:00
-- url     : https://prove2.me/theorems/2ef70328-5190-489e-904f-3e05e3b32161
-- title:
--   The digamma function minus $\log z-1/(2z)$ is at most $1/27$ on $\Re z=3/2$
-- statement:
--   For every complex $z$ with $\Re z=3/2$, the digamma function $\psi=\Gamma'/\Gamma$ satisfies $\big|\psi(z)-\big(\log z-\frac1{2z}\big)\big|\le\frac1{27}$, with the principal logarithm.
-- source:
--   H. A. Helfgott, Major arcs for Goldbach's problem, arXiv:1305.2897, page 34, display (4.10), intermediate line.

import Mathlib

open Complex
open scoped Real

namespace LL_DigammaBinet32_1128
theorem digamma_binet_three_halves_le (z : ℂ) (hz : z.re = 3 / 2) :
    ‖digamma z - (Complex.log z - 1 / (2 * z))‖ ≤ 1 / 27 := by sorry
end LL_DigammaBinet32_1128
