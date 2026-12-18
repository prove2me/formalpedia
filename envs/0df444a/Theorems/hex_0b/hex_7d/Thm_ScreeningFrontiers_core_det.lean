-- Prove2me | Theorems.hex_0b.hex_7d.Thm_ScreeningFrontiers_core_det
-- name    : ScreeningFrontiers.core_det
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T01:56:51.273902+00:00
-- url     : https://prove2.me/theorems/0b7dba75-f0a4-5fc2-ac55-7f9b754fbdd7
-- title:
--   A covering chain is an optimal menu
-- statement:
--   This is the main model with types $T = [\underline t, \overline t]$, where $v$ is continuous and nondecreasing in $t$ and $X$ is compact metrizable. Let $(Y, \preceq)$ be a nonempty compact chain along which $v(y,t) - v(x,t)$ is strictly increasing in $t$ for $x \prec y$. Let $A$ be a set of lotteries on $Y$ totally ordered by $\preceq_{st}$.
--
--   Suppose every allocation $x \in X$ is covered from below by $A$ at every type of a dense set $T_0$ with $\mu(T \setminus T_0) = 0$: some $a \in A$ has $v(a,t) = v(x,t)$ and $v(a,s) \le v(x,s)$ for all $s \ge t$. Then $Y$ is an optimal menu. Some IC and IR mechanism with allocations in $Y$ attains the maximum of
--   $$\mathbb E_\mu\bigl[\lambda(t)(v(x(t),t) - p(t)) + p(t)\bigr]$$
--   over all IC and IR mechanisms into $X$, for the type distribution $\mu$ and the redistributive weight $\lambda$.
--
--   The paper's proofs of Theorem 1 and Theorem 3 both establish this statement. A surplus-elasticity frontier and a generalized frontier each yield such a covering.
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, proofs of Theorem 1 (Appendix A.1) and Theorem 3 (Appendix A.4, pp. 66–67)

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders
import Definitions.hex_01.hex_81.Def_ScreeningFrontiers_GeneralizedFrontier
import Definitions.hex_30.hex_27.Def_ScreeningFrontiers_AdjLottery

open MeasureTheory Set

namespace ScreeningFrontiers

/-- **A covering chain is an optimal menu** (arXiv:2602.20087v2, proofs of Theorems 1 and 3,
Appendix A.1 and A.4). Let `Y` be a compact chain `(Y, r)` along which `v` has strictly
increasing differences, and `A` a set of lotteries on `Y` totally ordered by `⪯st`, such that
every allocation `x` is covered from below by `A` at every type of a dense set `T0` of full
measure (some `a ∈ A` gives type `t` the value `v(x,t)` and every higher type at most its value of
`x`). Then `Y` is an optimal menu for the type distribution and the redistributive welfare
weight. -/
theorem core_det {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (tl th : ℝ) (htl : tl < th) (v : X → ℝ → ℝ)
    (hv : ContinuousOn (fun z : X × ℝ => v z.1 z.2) (univ ×ˢ Icc tl th))
    (hvmono : ∀ x, MonotoneOn (v x) (Icc tl th))
    (Y : Set X) (hY : IsCompact Y) (hYne : Y.Nonempty) (r : X → X → Prop) (hr : IsTotalOn r Y)
    (hsid : ∀ x ∈ Y, ∀ y ∈ Y, r x y → x ≠ y → StrictMonoOn (fun t => v y t - v x t) (Icc tl th))
    (A : Set (Measure X)) (hA : ∀ a ∈ A, IsLotteryOn Y a)
    (hAtot : ∀ a ∈ A, ∀ b ∈ A, stLE r Y a b ∨ stLE r Y b a)
    (T0 : Set ℝ) (hT0 : T0 ⊆ Icc tl th) (hT0d : ∀ t ∈ Icc tl th, ∀ ε > 0, ∃ s ∈ T0, |s - t| < ε)
    (hcov : ∀ x : X, ∀ t ∈ T0, ∃ a ∈ A, lotteryValue v a t = v x t ∧
      ∀ s ∈ Icc tl th, t ≤ s → lotteryValue v a s ≤ v x s)
    (μ : Measure ℝ) (hμ : IsTypeDistribution (Icc tl th) μ) (hμ0 : μ (Icc tl th \ T0) = 0)
    (lam : ℝ → ℝ) (hlam : IsRedistributive (Icc tl th) μ lam) :
    OptimalMenu v (Icc tl th) univ μ lam Y := by sorry

end ScreeningFrontiers
