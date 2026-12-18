-- Prove2me | Theorems.hex_09.hex_df.Thm_ScreeningFrontiers_thm4_necessity
-- name    : ScreeningFrontiers.thm4_necessity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T01:57:30.17249+00:00
-- url     : https://prove2.me/theorems/09dfea81-1548-536f-a9b8-b5dbeb07189e
-- title:
--   Necessity in the characterization of robust optimality
-- statement:
--   Suppose $v(x,t) \ge 0$ for all $x$ and $t$. Let $Y = \{\varnothing, y_1, \dots, y_m\}$ be a finite menu, containing the outside option, that has the ordered incremental elasticity property.
--
--   If $Y$ is an optimal menu for profit maximization ($\lambda \equiv 0$) under **every** Borel type distribution on $[\underline t, \overline t]$, atoms allowed, then $Y$ is a generalized frontier.
--
--   This is the necessity direction of Theorem 4. The proof tests optimality against degenerate and binary priors. If some allocation were not covered by the lotteries on adjacent elements of $Y$, a binary prior would make offering it profitable.
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Theorem 4 (Characterization), p. 19; necessity proof, Appendix A.5, pp. 69–70

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders
import Definitions.hex_01.hex_81.Def_ScreeningFrontiers_GeneralizedFrontier
import Definitions.hex_30.hex_27.Def_ScreeningFrontiers_AdjLottery

open MeasureTheory Set

namespace ScreeningFrontiers

/-- **Necessity in the characterization theorem** (arXiv:2602.20087v2, Theorem 4, necessity
direction, Appendix A.5, pp. 69–70). Suppose `v ≥ 0` and `Y` is a finite menu containing the
outside option with the ordered incremental elasticity property. If `Y` is an optimal menu for
profit maximization under every Borel type distribution on `[t̲, t̄]`, then `Y` is a generalized
frontier. -/
theorem thm4_necessity {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (tl th : ℝ) (o : X) (v vt : X → ℝ → ℝ) (hM : IsScreeningModel tl th o v vt)
    (hv : ∀ x, ∀ t ∈ Icc tl th, 0 ≤ v x t)
    (Y : Set X) (hYfin : Y.Finite) (hoY : o ∈ Y) (hOIE : HasOIE v vt tl th Y)
    (hopt : ∀ μ : Measure ℝ, IsTypeDistribution (Icc tl th) μ →
      OptimalMenu v (Icc tl th) univ μ (fun _ => 0) Y) :
    IsGeneralizedFrontier v tl th Y := by sorry

end ScreeningFrontiers
