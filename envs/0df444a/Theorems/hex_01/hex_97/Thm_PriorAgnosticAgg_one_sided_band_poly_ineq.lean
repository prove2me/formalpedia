-- Prove2me | Theorems.hex_01.hex_97.Thm_PriorAgnosticAgg_one_sided_band_poly_ineq
-- name    : PriorAgnosticAgg.one_sided_band_poly_ineq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:22:39.622616+00:00
-- url     : https://prove2.me/theorems/0197c50b-97f8-511b-a27b-e979aac4f143
-- title:
--   Polynomial inequalities for the one-sided quadratic band certificate
-- statement:
--   **Polynomial inequalities for a one-sided quadratic band certificate.** Let $y=x-\tfrac12$ and
--   $$\varphi(x)=-y-\tfrac{109}{200}y^2-\tfrac{779}{200}y^3-\tfrac{1409}{200}y^4+\tfrac{201}{200}y^5 .$$
--   For all $a,b\in[0,1]$:
--
--   1. $$\Bigl(\frac{a+b}2+\frac{31}{50}(a-b)^2\Bigr)^2\le\frac14-\varphi(a)\,a-\varphi(b)\,b;$$
--   2. $$\Bigl(1-\frac{a+b}2\Bigr)^2\le\frac14+\varphi(a)(1-a)+\varphi(b)(1-b).$$
--
--   These are the two pointwise conditions of the multiplier certificate for general structures (Section 4.2). Condition 1 is for the upper envelope $A+\tfrac{31}{50}(x_1-x_2)^2$ and condition 2 for the lower envelope $A$, where $A$ is the arithmetic mean. Equality holds at $a=b=\tfrac12$. The constant $\tfrac{31}{50}$ is close to the largest one for which any such certificate can exist (about $0.6277$).
--
--   **Formalization Note.** The multiplier is given inline as a `let`-bound function.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4; certificate inequalities of the multiplier method

import Mathlib

namespace PriorAgnosticAgg
theorem one_sided_band_poly_ineq (a b : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    let φ : ℝ → ℝ := fun x => -(x - 1 / 2) - 109 / 200 * (x - 1 / 2) ^ 2 - 779 / 200 * (x - 1 / 2) ^ 3
        - 1409 / 200 * (x - 1 / 2) ^ 4 + 201 / 200 * (x - 1 / 2) ^ 5
    ((a + b) / 2 + 31 / 50 * (a - b) ^ 2) ^ 2 ≤ 1 / 4 - φ a * a - φ b * b ∧
      (1 - (a + b) / 2) ^ 2 ≤ 1 / 4 + φ a * (1 - a) + φ b * (1 - b) := by sorry
end PriorAgnosticAgg
