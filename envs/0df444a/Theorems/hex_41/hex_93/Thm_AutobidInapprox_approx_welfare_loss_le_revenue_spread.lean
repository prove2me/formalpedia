-- Prove2me | Theorems.hex_41.hex_93.Thm_AutobidInapprox_approx_welfare_loss_le_revenue_spread
-- name    : AutobidInapprox.approx_welfare_loss_le_revenue_spread
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:31:46.982079+00:00
-- url     : https://prove2.me/theorems/4193908f-8dd8-53ba-a924-183f88e7a1b0
-- title:
--   Approximate-equilibrium welfare loss versus revenue under multiplier spread $\kappa$
-- statement:
--   Let $I$ be a valid instance without reserve prices and with at least one autobidder, and let $0\le\beta\le1$. Let $(m,x)$ be a $\beta$-approximate autobidding equilibrium (Definition 2.5) whose multipliers have spread at most $\kappa$, meaning $m_i\le\kappa\,m_{i'}$ for all autobidders $i,i'$. Let $y$ be any feasible allocation. Then
--
--   $$
--   \kappa\bigl(\mathrm{Wel}(y)-\mathrm{Wel}(x)\bigr)\;\le\;(\kappa-1+\beta)\,\mathrm{Rev}(m,x).
--   $$
--
--   The welfare that an approximate equilibrium can lose is thus controlled by its revenue, with a factor that vanishes when $\beta=0$ and all multipliers coincide. Since multipliers lie in $[1,M]$, $\kappa=M$ is always admissible and recovers the cap version $M(\mathrm{Wel}(y)-\mathrm{Wel}(x))\le(M-1+\beta)\mathrm{Rev}$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.5 (p. 9), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Welfare loss versus revenue under multiplier spread `κ` for approximate equilibria**
(Definition 2.5 and the argument of Proposition 2.6, arXiv:2602.09110v1, pp. 8-9 and Section A.1,
p. 26). Let `(m, x)` be a `β`-approximate autobidding equilibrium with `0 ≤ β ≤ 1` on a valid
instance without reserve prices and at least one autobidder, whose multipliers have spread at most
`κ` (`m i ≤ κ · m i'` for all `i, i'`), and let `y` be any allocation. Then
`κ · (Wel(y) − Wel(x)) ≤ (κ − 1 + β) · Rev(m, x)`. Taking `κ = M` recovers
`approx_welfare_loss_le_revenue_cap`. -/
theorem approx_welfare_loss_le_revenue_spread {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (m : N → ℝ) (x y : N → S → ℝ) (heq : I.IsApproxEquilibrium β m x) (hy : IsAllocation y)
    (κ : ℝ) (hκ : ∀ i i', m i ≤ κ * m i') :
    κ * (I.welfare y - I.welfare x) ≤ (κ - 1 + β) * I.revenue m x := by
  sorry

end AutobidInapprox
