-- Prove2me | Theorems.hex_05.hex_87.Thm_AutobidInapprox_approx_welfare_revenue_gap
-- name    : AutobidInapprox.approx_welfare_revenue_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:00:31.714489+00:00
-- url     : https://prove2.me/theorems/05875b1f-9e31-57e5-bf1c-916a2cf69199
-- title:
--   $|\mathrm{Wel}-\mathrm{Rev}-\mathrm{cs}|\le\beta\,\mathrm{nc}$ at $\beta$-approximate equilibria
-- statement:
--   This result is the approximate-equilibrium counterpart of the identity $\mathrm{Wel}-\mathrm{Rev}=\mathrm{cs}$, which holds at exact autobidding equilibria by maximal pacing.
--
--   **Setting.** Let $(m,x)$ be a $\beta$-approximate autobidding equilibrium (Definition 2.5) of an instance without reserve prices and with cap $M$. Write $h_{ij}$ for the highest competing bid faced by autobidder $i$ on item $j$, and define:
--
--   1. the surplus of the autobidders at the cap, $\displaystyle\mathrm{cs}=\sum_{i:\,m_i=M}\sum_jx_{ij}(v_{ij}-h_{ij})$;
--   2. the payments of the other autobidders, $\displaystyle\mathrm{nc}=\sum_{i:\,m_i\ne M}\sum_jx_{ij}h_{ij}$.
--
--   **Claim.**
--
--   $$
--   \mathrm{cs}-\beta\,\mathrm{nc}\;\le\;\mathrm{Wel}(x)-\mathrm{Rev}(m,x)\;\le\;\mathrm{cs}+\beta\,\mathrm{nc}.
--   $$
--
--   So the gap between welfare and revenue is the capped surplus up to a $\beta$-fraction of the other autobidders' payments. Every price-of-anarchy refinement by capped surplus for exact equilibria therefore carries over to approximate ones with an additive $O(\beta)\cdot\mathrm{nc}$ error.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 Item 5 and Definition 2.5 (p. 8)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Welfare minus revenue at an approximate equilibrium** (Definition 2.5, p. 8, of
arXiv:2602.09110v1, approximating Item 5 (maximal pacing) of Definition 2.1). Let `(m, x)` be a
`β`-approximate autobidding equilibrium of an instance without reserve prices. With
`cs = Σ_{i : m_i = M} Σ_j x_{ij} (v_{ij} - h_{ij})` and `nc = Σ_{i : m_i ≠ M} Σ_j x_{ij} h_{ij}`
(`h` = highest competing bid),
`cs - β · nc ≤ Wel(x) - Rev(m, x) ≤ cs + β · nc`.
At `β = 0` this is the identity `Wel - Rev = cs` of exact equilibria. -/
theorem approx_welfare_revenue_gap {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (hNR : I.NoReserve) (β : ℝ) (m : N → ℝ) (x : N → S → ℝ)
    (heq : I.IsApproxEquilibrium β m x) :
    ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.highestOther m i j) else 0) - β * ∑ i, (if m i = I.M then 0 else ∑ j, x i j * I.highestOther m i j) ≤
      I.welfare x - I.revenue m x ∧
    I.welfare x - I.revenue m x ≤
      ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.highestOther m i j) else 0) + β * ∑ i, (if m i = I.M then 0 else ∑ j, x i j * I.highestOther m i j) := by
  sorry

end AutobidInapprox
