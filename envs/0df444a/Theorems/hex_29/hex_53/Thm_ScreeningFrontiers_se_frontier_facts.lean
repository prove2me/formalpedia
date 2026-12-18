-- Prove2me | Theorems.hex_29.hex_53.Thm_ScreeningFrontiers_se_frontier_facts
-- name    : ScreeningFrontiers.se_frontier_facts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T01:57:29.938763+00:00
-- url     : https://prove2.me/theorems/2953251e-609b-507f-8290-a63280f26b01
-- title:
--   A surplus-elasticity frontier is a compact chain with strict increasing differences
-- statement:
--   In the main model, let $X^\star$ be a surplus-elasticity frontier and consider the menu $X^\star \cup \{\varnothing\}$. Then:
--
--   1. the menu is compact;
--   2. it is totally ordered by the surplus order $x \preceq_{surplus} y \iff v(x,t) \le v(y,t)$ for all $t$;
--   3. whenever $x \preceq_{surplus} y$ and $x \ne y$, the increment $v(y,t) - v(x,t)$ is strictly increasing in $t \in [\underline t, \overline t]$.
--
--   Item 3 is the paper's observation (5) that preferences along the frontier have increasing differences. It holds because higher-surplus elements are less elastic and values are positive away from $\varnothing$.
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Section 3.1, eq. (5) and footnote 15, p. 13

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders
import Definitions.hex_01.hex_81.Def_ScreeningFrontiers_GeneralizedFrontier
import Definitions.hex_30.hex_27.Def_ScreeningFrontiers_AdjLottery

open MeasureTheory Set

namespace ScreeningFrontiers

/-- **A surplus-elasticity frontier is a compact chain with strict increasing differences**
(arXiv:2602.20087v2, Section 3.1, eq. (5) and footnote 15, p. 13). In the main model, if `Xs` is a
surplus-elasticity frontier then the menu `Xs ∪ {∅}` is compact, it is totally ordered by the
surplus order, and `v(y,t) − v(x,t)` is strictly increasing in `t` whenever `x` precedes `y ≠ x`
in that order. -/
theorem se_frontier_facts {X : Type*} [TopologicalSpace X] (tl th : ℝ) (o : X)
    (v vt : X → ℝ → ℝ) (hM : IsScreeningModel tl th o v vt) (Xs : Set X)
    (hXs : IsSEFrontier v vt o tl th Xs) :
    IsCompact (insert o Xs) ∧ IsTotalOn (surplusLE v tl th) (insert o Xs) ∧
      ∀ x ∈ insert o Xs, ∀ y ∈ insert o Xs, surplusLE v tl th x y → x ≠ y →
        StrictMonoOn (fun t => v y t - v x t) (Icc tl th) := by sorry

end ScreeningFrontiers
