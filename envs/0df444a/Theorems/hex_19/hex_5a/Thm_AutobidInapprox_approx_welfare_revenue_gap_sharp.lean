-- Prove2me | Theorems.hex_19.hex_5a.Thm_AutobidInapprox_approx_welfare_revenue_gap_sharp
-- name    : AutobidInapprox.approx_welfare_revenue_gap_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:03:04.1729+00:00
-- url     : https://prove2.me/theorems/195a7b8d-5c06-5bfe-bd46-11772fd63eff
-- title:
--   Sharpness of $\mathrm{cs}-\beta\,\mathrm{nc}\le\mathrm{Wel}-\mathrm{Rev}\le\mathrm{cs}+\beta\,\mathrm{nc}$
-- statement:
--   This result shows that the two-sided bound
--
--   $$
--   \mathrm{cs}-\beta\,\mathrm{nc}\le\mathrm{Wel}(x)-\mathrm{Rev}(m,x)\le\mathrm{cs}+\beta\,\mathrm{nc}
--   $$
--
--   for $\beta$-approximate autobidding equilibria (Definition 2.5) is sharp. Here $\mathrm{cs}$ is the surplus of the autobidders at the cap and $\mathrm{nc}$ is the total payment, at highest competing bids, of the other autobidders.
--
--   **Claim.** Let $\beta\le1$ and let $c$ satisfy $-\beta\le c\le\beta$. There is a valid instance without reserve prices, with two autobidders and one item, and a $\beta$-approximate autobidding equilibrium $(m,x)$, such that:
--
--   1. no autobidder is at the cap, so $\mathrm{cs}=0$;
--   2. $\mathrm{nc}=1$;
--   3. $\mathrm{Wel}(x)-\mathrm{Rev}(m,x)=c$.
--
--   Hence every value of the interval $[\mathrm{cs}-\beta\,\mathrm{nc},\,\mathrm{cs}+\beta\,\mathrm{nc}]$ is attained, including both endpoints.
--
--   In the witness, the cap is $M=2$ and both multipliers are $1$. The winner values the item at $1+c$, and the loser values it at $1$, so the winner pays $1$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 Item 5 and Definition 2.5 (p. 8)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The welfare-revenue gap bounds for approximate equilibria are sharp** (Definition 2.5, p. 8,
of arXiv:2602.09110v1). For every `β ≤ 1` and every `c` with `-β ≤ c ≤ β` there is a valid no-reserve
instance with two autobidders and one item and a `β`-approximate autobidding equilibrium in which no
autobidder is at the cap (so the capped surplus `cs` is `0`), the uncapped payments total `nc = 1`, and
`Wel(x) - Rev(m, x) = c`. Hence every value in the interval `[cs - β·nc, cs + β·nc]` of
`approx_welfare_revenue_gap` is attained, including both endpoints. -/
theorem approx_welfare_revenue_gap_sharp (β c : ℝ) (hβ1 : β ≤ 1) (hc1 : -β ≤ c) (hc2 : c ≤ β) :
    ∃ (I : Instance (Fin 2) (Fin 1)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 1 → ℝ),
      I.Valid ∧ I.NoReserve ∧ I.IsApproxEquilibrium β m x ∧
      ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.highestOther m i j) else 0) = 0 ∧
      ∑ i, (if m i = I.M then 0 else ∑ j, x i j * I.highestOther m i j) = 1 ∧
      I.welfare x - I.revenue m x = c := by
  sorry

end AutobidInapprox
