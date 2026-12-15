-- Prove2me | Theorems.hex_26.hex_21.Thm_XYSort_rounding
-- name    : XYSort.rounding
-- status  : Proved
-- author  : @orz
-- created : 2026-12-15T19:40:47.513653+00:00
-- url     : https://prove2.me/theorems/2621e52b-34ba-5513-8012-0ac120214eef
-- title:
--   Appendix A.2 — Integer rounding
-- statement:
--   Each row with value at least $1/(2R^6)$ still has value at least one after scaling by $R^{10}$ and rounding with coordinate error at most one, when $R\ge2$ bounds the dimension and coefficient magnitudes.
-- source:
--   https://zamir.prof/pub/xysort.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

namespace XYSort
theorem rounding {m q : ℕ} (F : Fin m → Fin q → ℝ) (z : Fin q → ℝ)
    (u : Fin q → ℤ) (R : ℝ) (hR : 2 ≤ R) (hq : (q : ℝ) ≤ R)
    (hF : ∀ i j, |F i j| ≤ R) (hu : ∀ j, |(u j : ℝ) - R^10 * z j| ≤ 1)
    (i : Fin m) (hi : 1 / (2*R^6) ≤ ∑ j, F i j * z j) :
    1 ≤ ∑ j, F i j * (u j : ℝ) := by sorry
end XYSort
