-- Prove2me | Theorems.hex_1b.hex_84.Thm_ChoresWMMS_two_agent_worst_weights
-- name    : ChoresWMMS.two_agent_worst_weights
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:12:54.875024+00:00
-- url     : https://prove2.me/theorems/1b845860-fdca-5c06-8ecd-b03aa0327857
-- title:
--   Two agents: weights $(\sqrt3-1,2-\sqrt3)$ force ratio $\frac{\sqrt3+1}{2}$, which always suffices
-- statement:
--   This is the motivating statement at the start of Section 6 (p. 18): "As shown in [35], when the two weights are $w_1=\sqrt3-1$ and $w_2=2-\sqrt3$, there exist valuation profiles for which no allocation can be better than $\frac{\sqrt3+1}{2}$-WMMS. This is in fact the worst-case weight distribution; for any weight distribution and any valuation profiles, a $\frac{\sqrt3+1}{2}$-WMMS allocation exists."
--
--   1. **Lower bound at the worst weights.** There is a two-agent instance with weights $w_1=\sqrt3-1$ and $w_2=2-\sqrt3$, so that $w_1+w_2=1$ and $w_1/w_2=\sqrt3+1$, and with positive WMMS values, such that every allocation $(X_1,X_2)$ satisfies
--   $$\max\Big\{\frac{v_1(X_1)}{\mathrm{WMMS}_1},\frac{v_2(X_2)}{\mathrm{WMMS}_2}\Big\}\ \ge\ \frac{\sqrt3+1}{2}.$$
--   2. **Universal upper bound.** For every two-agent instance with positive weights $w_1\ge w_2$ and nonnegative costs, there is an allocation $X$ with $v_i(X_i)\le\frac{\sqrt3+1}{2}\,\mathrm{WMMS}_i$ for $i=1,2$.
--
--   Together, $\frac{\sqrt3+1}{2}\approx1.366$ is the optimal WMMS approximation ratio for two agents with arbitrary weights, and it is attained at the weight ratio $\sqrt3+1$. In terms of Theorem 6, $f(\sqrt3+1)=\max_{\alpha\ge1}f(\alpha)=\frac{\sqrt3+1}{2}$.
--
--   **Formalization Note** Agents are `Fin 2`, so the paper's $a_1$ and $a_2$ are agents `0` and `1`. Item 2 quantifies over any finite item type.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 6, p. 18: 'As shown in [35], when the two weights are w1 = sqrt3 - 1 and w2 = 2 - sqrt3, there exist valuation profiles for which no allocation can be better than (sqrt3+1)/2-WMMS. This is in fact the worst-case weight distribution; for any weight distribution and any valuation profiles, a (sqrt3+1)/2-WMMS allocation exists.'

import Definitions.hex_68.hex_23.Def_ChoresWMMS_TwoAgent

namespace ChoresWMMS

open Finset

theorem two_agent_worst_weights :
    (∃ (m : ℕ) (I : Instance (Fin 2) (Fin m)),
      I.Valid ∧ I.w 0 = Real.sqrt 3 - 1 ∧ I.w 1 = 2 - Real.sqrt 3 ∧
      0 < WMMS I 0 ∧ 0 < WMMS I 1 ∧
      ∀ A : Fin m → Fin 2,
        (Real.sqrt 3 + 1) / 2 ≤
          max (I.cost 0 (bundle A 0) / WMMS I 0) (I.cost 1 (bundle A 1) / WMMS I 1)) ∧
    (∀ {M : Type} [Fintype M] [DecidableEq M] (I : Instance (Fin 2) M),
      I.Valid → I.w 1 ≤ I.w 0 → ∃ A : M → Fin 2, IsApproxWMMS I ((Real.sqrt 3 + 1) / 2) A) := by sorry

end ChoresWMMS
