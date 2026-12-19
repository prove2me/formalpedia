-- Prove2me | Theorems.hex_10.hex_04.Thm_ChoresWMMS_two_agent_strict_improvement
-- name    : ChoresWMMS.two_agent_strict_improvement
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:16:51.293163+00:00
-- url     : https://prove2.me/theorems/1004a604-8cea-54f7-9dc5-9a2774267b09
-- title:
--   Two agents: for $\alpha\ne\sqrt3+1$, a strictly better than $\frac{\sqrt3+1}2$-WMMS allocation exists
-- statement:
--   This answers the question Section 6 (p. 18) asks about the worst-case weight distribution for two agents: "if the two agents have a different weight distribution, to what extent can the approximation ratio be improved?"
--
--   Let $\alpha=w_1/w_2\ge1$ with $\alpha\ne\sqrt3+1$, and let $f$ be the piecewise curve of Theorem 6. Then:
--
--   1. the curve lies strictly below its maximum:
--   $$
--   f(\alpha)<\frac{\sqrt3+1}{2};
--   $$
--   2. consequently, every two-agent instance with positive weights $w_1=\alpha w_2$ and nonnegative costs admits a $\rho$-WMMS allocation for some $\rho<\frac{\sqrt3+1}2\approx1.366$.
--
--   So the weight distribution $w_1=\sqrt3-1$, $w_2=2-\sqrt3$ of Wang et al., with ratio $\alpha=\sqrt3+1$, is the unique worst case. For every other ratio, the guarantee $\frac{\sqrt3+1}2$ is strictly improved.
--
--   **Formalization Note** `twoAgentFormula α` is the piecewise function $f(\alpha)$ displayed in Theorem 6. Part 2 uses the platform theorem `ChoresWMMS.lemma_4`, the upper bound $f(\alpha)$ for every instance in $\Sigma(\alpha)$.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 6, p. 18: 'This is in fact the worst-case weight distribution ... if the two agents have a different weight distribution, to what extent can the approximation ratio be improved?'; Theorem 6 (p. 18), Lemma 4 (p. 21), Figure 3.

import Definitions.hex_68.hex_23.Def_ChoresWMMS_TwoAgent

namespace ChoresWMMS

open Finset

theorem two_agent_strict_improvement (α : ℝ) (hα : 1 ≤ α) (hne : α ≠ Real.sqrt 3 + 1) :
    twoAgentFormula α < (Real.sqrt 3 + 1) / 2 ∧
    ∀ {M : Type} [Fintype M] [DecidableEq M] (I : Instance (Fin 2) M), I.Valid →
      I.w 0 = α * I.w 1 →
      ∃ ρ : ℝ, ρ < (Real.sqrt 3 + 1) / 2 ∧ ∃ A : M → Fin 2, IsApproxWMMS I ρ A := by sorry

end ChoresWMMS
