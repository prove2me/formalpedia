-- Prove2me | Theorems.hex_30.hex_f7.Thm_Helfgott_ramareMoebius_small_book
-- name    : Helfgott.ramareMoebius_small_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T05:57:20.575527+00:00
-- url     : https://prove2.me/theorems/30f7c1ac-22c8-5e90-a980-723bbd9832c1
-- title:
--   Ramaré–Möbius bound on the verified range 11815 ≤ x ≤ 6·10^5
-- statement:
--   For every real x with 11815 ≤ x ≤ 600000, |sum_{n ≤ x} mu(n)/n| ≤ 0.03 / log x. This is the finite-verification half of Helfgott's note mobius003.tex (hypothesis (m): |m(n)| log(n+1) ≤ 0.03 on 11815 ≤ n ≤ 6·10^5).
-- source:
--   https://github.com/Garald1/RSBounds (note mobius003.tex, MoebiusInputs.SmallMoebiusSum)

import Mathlib

open Finset
open scoped ArithmeticFunction.Moebius

namespace Helfgott

theorem ramareMoebius_small_book (x : ℝ) (hx : 11815 ≤ x) (h2 : x ≤ 600000) :
    |∑ n ∈ Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ) / n| ≤ 0.03 / Real.log x := by sorry

end Helfgott
