-- Prove2me | Theorems.hex_24.hex_13.Thm_ChoresWMMS_theorem_5_ratio_values
-- name    : ChoresWMMS.theorem_5_ratio_values
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:28:59.641206+00:00
-- url     : https://prove2.me/theorems/2413327f-e967-5ff3-800a-0df50806213e
-- title:
--   The Theorem 5 ratio $\alpha_n=\frac{n+\sqrt{5n^2-4n}}{2n}$: identity, small values, golden-ratio limit
-- statement:
--   These are the numerical facts stated after Theorem 5 (Section 5.2), together with the identity that the proof of Theorem 5 (Appendix C.2) relies on.
--
--   For an integer $n\ge1$ let
--
--   $$
--   \alpha_n=\frac{n+\sqrt{5n^2-4n}}{2n},
--   $$
--
--   the lower bound of Theorem 5 for $n$ agents. Then:
--
--   1. $\alpha_n$ is the positive root of $n\alpha^2=n\alpha+(n-1)$. Equivalently $1+\frac{n-1}{n\alpha_n}=\alpha_n$ and $\frac1{\alpha_n}+\frac{n-1}{n\alpha_n^2}=1$. These are the facts used in Case 2 of the proof and in the normalization $\sum_iw_i=1$.
--   2. $\alpha_2=\frac{1+\sqrt3}{2}$, with $1.366<\alpha_2<1.367$. This matches the two-agent lower bound of [35].
--   3. $1.457<\alpha_3<1.458$.
--   4. $\alpha_4=\frac32$.
--   5. $\alpha_n\to\frac{1+\sqrt5}{2}$, the golden ratio, as $n\to\infty$.
--
--   **Formalization Note.** The statement spells out $\alpha_n$ in each item. Item 1 is stated as the polynomial identity $n\alpha_n^2=n\alpha_n+(n-1)$ for every $n\ge1$.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 5.2, p. 17 (remarks after Theorem 5), and Appendix C.2, p. 34 (Case 2: 1 + (n-1)/(n alpha) = alpha; sum of weights = 1)

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic

namespace ChoresWMMS

open Filter Topology

theorem theorem_5_ratio_values :
    (∀ n : ℕ, 1 ≤ n →
      (n : ℝ) * (((n : ℝ) + Real.sqrt (5 * (n : ℝ) ^ 2 - 4 * n)) / (2 * n)) ^ 2 =
        (n : ℝ) * (((n : ℝ) + Real.sqrt (5 * (n : ℝ) ^ 2 - 4 * n)) / (2 * n)) + ((n : ℝ) - 1)) ∧
    ((2 : ℝ) + Real.sqrt (5 * 2 ^ 2 - 4 * 2)) / (2 * 2) = (1 + Real.sqrt 3) / 2 ∧
    (1.366 : ℝ) < (1 + Real.sqrt 3) / 2 ∧ (1 + Real.sqrt 3) / 2 < 1.367 ∧
    (1.457 : ℝ) < ((3 : ℝ) + Real.sqrt (5 * 3 ^ 2 - 4 * 3)) / (2 * 3) ∧
    ((3 : ℝ) + Real.sqrt (5 * 3 ^ 2 - 4 * 3)) / (2 * 3) < 1.458 ∧
    ((4 : ℝ) + Real.sqrt (5 * 4 ^ 2 - 4 * 4)) / (2 * 4) = 3 / 2 ∧
    Tendsto (fun n : ℕ => ((n : ℝ) + Real.sqrt (5 * (n : ℝ) ^ 2 - 4 * n)) / (2 * n)) atTop
      (𝓝 ((1 + Real.sqrt 5) / 2)) := by sorry

end ChoresWMMS
