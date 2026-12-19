-- Prove2me | Theorems.hex_41.hex_4d.Thm_AutobidInapprox_approx_poa_multiplier_spread_capped_surplus
-- name    : AutobidInapprox.approx_poa_multiplier_spread_capped_surplus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:32:36.418492+00:00
-- url     : https://prove2.me/theorems/414de2fd-3eae-5837-bbcd-a967950ed8a9
-- title:
--   Spread $\kappa$, approximate: $\kappa\,\mathrm{Wel}(y)+(\kappa-1+\beta)\mathrm{cs}\le(2\kappa-1+\beta)\mathrm{Wel}(x)+\beta(\kappa-1+\beta)\mathrm{nc}$
-- statement:
--   This is the approximate-equilibrium version of the capped-surplus refinement of the price-of-anarchy bound with parameter $\kappa$.
--
--   **Setting.** Let $(m,x)$ be a $\beta$-approximate autobidding equilibrium (Definition 2.5) with $0\le\beta\le1$ on a valid instance without reserve prices, whose multipliers satisfy $m_i\le\kappa\,m_{i'}$ for all autobidders $i,i'$. Let $y$ be any allocation, and let $h_{ij}$ be the highest competing bid faced by autobidder $i$ on item $j$. Define:
--
--   1. the surplus of the capped autobidders, $\displaystyle\mathrm{cs}=\sum_{i:\,m_i=M}\sum_jx_{ij}(v_{ij}-h_{ij})$;
--   2. the payments of the other autobidders, $\displaystyle\mathrm{nc}=\sum_{i:\,m_i\ne M}\sum_jx_{ij}h_{ij}$.
--
--   **Claim.**
--
--   $$
--   \kappa\,\mathrm{Wel}(y)+(\kappa-1+\beta)\,\mathrm{cs}\le(2\kappa-1+\beta)\,\mathrm{Wel}(x)+\beta(\kappa-1+\beta)\,\mathrm{nc}.
--   $$
--
--   At $\beta=0$ this is the exact bound $\kappa\,\mathrm{OPT}+(\kappa-1)\,\mathrm{cs}\le(2\kappa-1)\,\mathrm{Wel}$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.5 (p. 8), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Multiplier spread price of anarchy with the capped surplus, for approximate equilibria**
(Definition 2.5, p. 8, and the argument of Proposition 2.6, p. 9, with its proof in Section A.1,
p. 26, of arXiv:2602.09110v1). Let `(m, x)` be a `β`-approximate autobidding equilibrium with
`0 ≤ β ≤ 1` on a valid instance without reserve prices whose multipliers satisfy `m_i ≤ κ m_{i'}` for all `i, i'`, and let `y` be any allocation.
Write `cs = Σ_{i : m_i = M} Σ_j x_{ij} (v_{ij} - h_{ij})` and
`nc = Σ_{i : m_i ≠ M} Σ_j x_{ij} h_{ij}` (`h` = highest competing bid). Then
`κ · Wel(y) + (κ - 1 + β) · cs ≤ (2κ - 1 + β) · Wel(x) + β (κ - 1 + β) · nc`. -/
theorem approx_poa_multiplier_spread_capped_surplus {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (m : N → ℝ) (x y : N → S → ℝ) (heq : I.IsApproxEquilibrium β m x) (hy : IsAllocation y)
    (κ : ℝ) (hκ : ∀ i i', m i ≤ κ * m i') :
    κ * I.welfare y +
      (κ - 1 + β) *
        ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.highestOther m i j) else 0) ≤
      (2 * κ - 1 + β) * I.welfare x +
        β * (κ - 1 + β) *
          ∑ i, (if m i = I.M then 0 else ∑ j, x i j * I.highestOther m i j) := by
  sorry

end AutobidInapprox
