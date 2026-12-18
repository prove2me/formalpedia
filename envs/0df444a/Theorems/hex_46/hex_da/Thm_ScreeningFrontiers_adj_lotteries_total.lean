-- Prove2me | Theorems.hex_46.hex_da.Thm_ScreeningFrontiers_adj_lotteries_total
-- name    : ScreeningFrontiers.adj_lotteries_total
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T01:57:54.409624+00:00
-- url     : https://prove2.me/theorems/46da8f0a-5486-5db4-87d3-f64f4a3d011a
-- title:
--   Adjacent two-point lotteries are totally ordered by stochastic dominance
-- statement:
--   Let $\preceq$ be a total order on a set $Y$. Every lottery $(1-\alpha)\delta_y + \alpha\delta_{y'}$ supported on two adjacent elements $y \preceq y'$ of $Y$, with $\alpha \in [0,1]$, is a lottery on $Y$.
--
--   Any two such lotteries $a, b$ are comparable in the induced stochastic dominance order: $a \preceq_{st} b$ or $b \preceq_{st} a$. Here $a \preceq_{st} b$ means $\mathbb E_a[h] \le \mathbb E_b[h]$ for every bounded measurable $h$ that is nondecreasing along $\preceq$ on $Y$.
--
--   The reason is that two pairs of adjacent elements either coincide or lie one entirely below the other. Comparability is what lets reconstructed lotteries be treated as a one-dimensional allocation space.
--
--   **Formalization Note** The space of allocations is assumed to have measurable singletons, so that a point mass at an element of $Y$ gives zero mass to the complement of $Y$.
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Section 4.1, p. 24: the set A of lotteries on adjacent frontier elements is totally ordered by the stochastic dominance order

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders
import Definitions.hex_01.hex_81.Def_ScreeningFrontiers_GeneralizedFrontier
import Definitions.hex_30.hex_27.Def_ScreeningFrontiers_AdjLottery

open MeasureTheory Set

namespace ScreeningFrontiers

/-- **Adjacent two-point lotteries are stochastically ordered** (arXiv:2602.20087v2, p. 24: the set
`A` of lotteries supported on two adjacent frontier elements "is totally ordered by `⪯st`"). For a
total order `r` on `Y`, every lottery supported on two adjacent elements of `(Y, r)` is a lottery
on `Y`, and any two such lotteries are comparable in the stochastic dominance order `⪯st` induced
by `r`. -/
theorem adj_lotteries_total {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] (r : X → X → Prop) (Y : Set X)
    (hr : IsTotalOn r Y) :
    (∀ a ∈ adjLotteries r Y, IsLotteryOn Y a) ∧
      ∀ a ∈ adjLotteries r Y, ∀ b ∈ adjLotteries r Y, stLE r Y a b ∨ stLE r Y b a := by sorry

end ScreeningFrontiers
