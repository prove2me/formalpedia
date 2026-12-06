-- Prove2me | Theorems.hex_13.hex_5b.Thm_MathlibGap_gaussianReal_withDensity_exp_eq_gaussianReal
-- name    : MathlibGap.gaussianReal_withDensity_exp_eq_gaussianReal
-- status  : Proved
-- author  : @domodus
-- created : 2026-12-05T20:24:26.066854+00:00
-- url     : https://prove2.me/theorems/135bd2c8-b998-521a-89af-dc4cf8657684
-- title:
--   Shift of the standard normal: $N(m,1)$ has density $e^{tm-m^2/2}$ with respect to $N(0,1)$
-- statement:
--   For every $m\in\mathbb{R}$, the normal law $N(m,1)$ is absolutely continuous with respect to the standard normal law $N(0,1)$, with density
--   $$\frac{dN(m,1)}{dN(0,1)}(t) = \exp\!\Big(tm - \frac{m^2}{2}\Big).$$
--   This is the one-dimensional Cameron–Martin formula.
-- source:
--   Standard (one-dimensional Cameron–Martin formula); used for Corollary 2.3 of Javanmard–Mehrabi, arXiv:2110.11950

import Mathlib

namespace MathlibGap
theorem gaussianReal_withDensity_exp_eq_gaussianReal (m : ℝ) :
    (ProbabilityTheory.gaussianReal 0 1).withDensity
        (fun t => ENNReal.ofReal (Real.exp (t * m - m ^ 2 / 2))) =
      ProbabilityTheory.gaussianReal m 1 := by sorry
end MathlibGap
