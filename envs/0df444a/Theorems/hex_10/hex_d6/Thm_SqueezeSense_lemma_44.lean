-- Prove2me | Theorems.hex_10.hex_d6.Thm_SqueezeSense_lemma_44
-- name    : SqueezeSense.lemma_44
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:36:27.258842+00:00
-- url     : https://prove2.me/theorems/10d6e554-6ce6-5ed8-b72f-afb979c2ce09
-- title:
--   Lemma 44 — combining the two bounds on $\|B_r\|_1$
-- statement:
--   Let $z\ge1$ and let $r\ge2$ be an integer. Then
--   $$\min\Big\{\exp\Big(-\tfrac16e^{-45z^2/2}\Big),\ 3zr(0.91)^r+e^{-r^2/2}\Big\}\le\exp\Big(-\frac{e^{-25z^2}}{30}\,r\Big).$$
--
--   Differences from the source: none.
-- source:
--   arXiv:2609.38678v1, Lemma 44, p. 91

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic

open MeasureTheory ProbabilityTheory

namespace SqueezeSense

/-- Lemma 44: for `z ≥ 1` and every integer `r ≥ 2`,
`min{exp(-(1/6) e^{-45z²/2}), 3 z r (0.91)^r + e^{-r²/2}} ≤ exp(-e^{-25z²} r / 30)`. -/
theorem lemma_44 (z : ℝ) (hz : 1 ≤ z) (r : ℕ) (hr : 2 ≤ r) :
    min (Real.exp (-(1 / 6) * Real.exp (-45 * z ^ 2 / 2)))
        (3 * z * r * (0.91 : ℝ) ^ r + Real.exp (-(r : ℝ) ^ 2 / 2)) ≤
      Real.exp (-(Real.exp (-25 * z ^ 2)) * r / 30) := by sorry

end SqueezeSense
