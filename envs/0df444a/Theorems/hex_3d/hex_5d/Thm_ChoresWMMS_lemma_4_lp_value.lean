-- Prove2me | Theorems.hex_3d.hex_5d.Thm_ChoresWMMS_lemma_4_lp_value
-- name    : ChoresWMMS.lemma_4_lp_value
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:09:55.584866+00:00
-- url     : https://prove2.me/theorems/3d5da413-90fa-5750-8c6b-f4651981cead
-- title:
--   Lemma 4: the LP over Table 9 has optimal value exactly $f(w_1/w_2)$
-- statement:
--   This is the value of the linear program LP at the end of the proof of Lemma 4 (Appendix D.1), whose optimum the paper obtains from a Mathematica computation.
--
--   Fix $x=w_1/w_2\ge1$. The program maximizes $t$ over $0\le a,b,c,d\le1$, subject to the eight constraints coming from the candidate allocations of Table 9:
--
--   $$
--   \begin{aligned}
--   t&\le(1-b)x+c, & t&\le a+\tfrac dx,\\
--   t&\le\max\{a+\tfrac{1-d}x,\ 1-c+(1-b)x\}, & t&\le\max\{1-a+\tfrac dx,\ bx+c\},\\
--   t&\le\max\{(1-a)+\tfrac{1-d}x,\ x\}, & t&\le bx+1-c,\\
--   t&\le\max\{1+\tfrac{1-d}x,\ (1-b)x\}, & t&\le\max\{1-a+\tfrac1x,\ bx\}.
--   \end{aligned}
--   $$
--
--   Its optimal value is exactly
--
--   $$
--   t^*=f(x)=\begin{cases}\tfrac12+\tfrac x2, & 1\le x<\tfrac{\sqrt5+1}2,\\ 1+\tfrac1{2x}, & \tfrac{\sqrt5+1}2\le x<\sqrt2+1,\\ \tfrac x2, & \sqrt2+1\le x<\sqrt3+1,\\ 1+\tfrac1x, & x\ge\sqrt3+1,\end{cases}
--   $$
--
--   and the maximum is attained. This is the step "the command returns that the optimal value $t^*$ of LP is … exactly $f(\alpha)$", now proved without computer algebra.
--
--   **Formalization Note.** The constraints are those printed in the LP of Appendix D.1, written with $x=w_1/w_2$ and dividing each ratio by the relevant weight. The fifth constraint is the printed $t\le\max\{(1-a)+(1-d)\tfrac{w_2}{w_1},\tfrac{w_1}{w_2}\}$. The Mathematica command in the paper uses the stronger constraint $t\le x$ there; the optimum is the same. $f$ is `ChoresWMMS.twoAgentFormula`.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix D.1, pp. 35-37: program LP (max t subject to eight constraints, 0 <= a,b,c,d <= 1) and the Mathematica result t* = f(alpha)

import Definitions.hex_68.hex_23.Def_ChoresWMMS_TwoAgent

namespace ChoresWMMS

theorem lemma_4_lp_value (x : ℝ) (hx : 1 ≤ x) :
    IsGreatest {t : ℝ | ∃ a b c d : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ 0 ≤ c ∧ c ≤ 1 ∧
        0 ≤ d ∧ d ≤ 1 ∧
        t ≤ (1 - b) * x + c ∧
        t ≤ a + d / x ∧
        t ≤ max (a + (1 - d) / x) (1 - c + (1 - b) * x) ∧
        t ≤ max (1 - a + d / x) (b * x + c) ∧
        t ≤ max ((1 - a) + (1 - d) / x) x ∧
        t ≤ b * x + 1 - c ∧
        t ≤ max (1 + (1 - d) / x) ((1 - b) * x) ∧
        t ≤ max (1 - a + 1 / x) (b * x)}
      (twoAgentFormula x) := by sorry

end ChoresWMMS
