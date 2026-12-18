-- Prove2me | Theorems.hex_31.hex_ac.Thm_ChoresWMMS_two_agent_curve_shape
-- name    : ChoresWMMS.two_agent_curve_shape
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:31:52.026788+00:00
-- url     : https://prove2.me/theorems/31ac064a-8ac1-5534-a6e4-47126aded990
-- title:
--   Shape of the two-agent curve $f(\alpha)$: breakpoints, maximum $\frac{\sqrt3+1}{2}$ at $\alpha=\sqrt3+1$, limit $1$
-- statement:
--   These are the shape properties of the optimal two-agent approximation curve $f$ of Theorem 6 that Section 6 and Figure 3 describe. Here
--
--   $$
--   f(\alpha)=\begin{cases}\tfrac12+\tfrac\alpha2, & 1\le\alpha<\tfrac{\sqrt5+1}{2},\\[2pt] 1+\tfrac1{2\alpha}, & \tfrac{\sqrt5+1}{2}\le\alpha<\sqrt2+1,\\[2pt] \tfrac\alpha2, & \sqrt2+1\le\alpha<\sqrt3+1,\\[2pt] 1+\tfrac1\alpha, & \alpha\ge\sqrt3+1,\end{cases}
--   $$
--
--   and $\alpha=w_1/w_2\ge1$ is the ratio of the two weights. The curve has the following properties.
--
--   1. $f(1)=1$: with equal weights an exact WMMS allocation always exists.
--   2. $f(\alpha)>1$ for every $\alpha>1$. This is the curve-side content of Corollary 1.
--   3. The pieces agree at the breakpoints, as drawn in Figure 3: $f\bigl(\tfrac{\sqrt5+1}{2}\bigr)=\tfrac{\sqrt5+3}{4}$, $f(\sqrt2+1)=\tfrac{\sqrt2+1}{2}$ and $f(\sqrt3+1)=\tfrac{\sqrt3+1}{2}$. At each breakpoint the left piece's formula gives the same value.
--   4. $f(\alpha)\le\tfrac{\sqrt3+1}{2}$ for every $\alpha\ge1$, with equality at $\alpha=\sqrt3+1$, i.e. $w_1=\sqrt3-1$ and $w_2=2-\sqrt3$. The weights of [35] are therefore the worst case, and for any two agents a $\tfrac{\sqrt3+1}{2}$-WMMS allocation exists.
--   5. $f(\alpha)\to1$ as $\alpha\to\infty$.
--
--   **Formalization Note.** $f$ is the published `ChoresWMMS.twoAgentFormula`. Agreement at a breakpoint is stated as the equality of the two adjacent formulas there.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 6, pp. 17-18: Figure 3 (curve of f(alpha) with breakpoint values) and the remark that w1 = sqrt3 - 1, w2 = 2 - sqrt3 is the worst-case weight distribution

import Definitions.hex_68.hex_23.Def_ChoresWMMS_TwoAgent

namespace ChoresWMMS

open Filter Topology

theorem two_agent_curve_shape :
    twoAgentFormula 1 = 1 ∧
    (∀ α : ℝ, 1 < α → 1 < twoAgentFormula α) ∧
    (1 / 2 + (Real.sqrt 5 + 1) / 2 / 2 = 1 + 1 / (2 * ((Real.sqrt 5 + 1) / 2)) ∧
      twoAgentFormula ((Real.sqrt 5 + 1) / 2) = (Real.sqrt 5 + 3) / 4) ∧
    (1 + 1 / (2 * (Real.sqrt 2 + 1)) = (Real.sqrt 2 + 1) / 2 ∧
      twoAgentFormula (Real.sqrt 2 + 1) = (Real.sqrt 2 + 1) / 2) ∧
    ((Real.sqrt 3 + 1) / 2 = 1 + 1 / (Real.sqrt 3 + 1) ∧
      twoAgentFormula (Real.sqrt 3 + 1) = (Real.sqrt 3 + 1) / 2) ∧
    (∀ α : ℝ, 1 ≤ α → twoAgentFormula α ≤ (Real.sqrt 3 + 1) / 2) ∧
    Tendsto twoAgentFormula atTop (𝓝 1) := by sorry

end ChoresWMMS
