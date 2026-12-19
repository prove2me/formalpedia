-- Prove2me | Theorems.hex_2b.hex_7b.Thm_PriorAgnosticAgg_negquad_q1
-- name    : PriorAgnosticAgg.negquad_q1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:30:17.946612+00:00
-- url     : https://prove2.me/theorems/2b7bb774-6344-53d9-b33f-f9d5cedc1654
-- title:
--   Lower-envelope certificate for $M_{-2}$
-- statement:
--   **Lower-envelope certificate for the power mean $M_{-2}$.** Let
--   $$\varphi(x)=-t+t^2-2t^3,\qquad t=x-\tfrac12 .$$
--   For $a,b\in[0,1]$ let
--   $$M_{-2}(a,b)=ab\sqrt{\frac{2}{a^2+b^2}}\qquad(\text{and }0\text{ at the origin}).$$
--   Then for every $y$ with $M_{-2}(a,b)\le y\le1$,
--   $$(1-y)^2\ \le\ \tfrac14+\varphi(a)(1-a)+\varphi(b)(1-b).$$
--
--   This is the "$q=1$" half of a multiplier certificate for general-minimax aggregation (Section 4.2, minimax value $\tfrac14$). Any aggregator lying above $M_{-2}$ satisfies the high-state inequality with this multiplier.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
universe u

namespace PriorAgnosticAgg
theorem negquad_q1 (a b y : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hy1 : a * b * Real.sqrt (2 / (a ^ 2 + b ^ 2)) ≤ y) (hy2 : y ≤ 1) :
    (1 - y) ^ 2 ≤ 1 / 4 + (-(a - 1 / 2) + (a - 1 / 2) ^ 2 - 2 * (a - 1 / 2) ^ 3) * (1 - a) + (-(b - 1 / 2) + (b - 1 / 2) ^ 2 - 2 * (b - 1 / 2) ^ 3) * (1 - b) := by sorry
end PriorAgnosticAgg
