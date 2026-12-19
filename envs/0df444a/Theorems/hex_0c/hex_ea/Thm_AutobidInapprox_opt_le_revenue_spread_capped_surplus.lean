-- Prove2me | Theorems.hex_0c.hex_ea.Thm_AutobidInapprox_opt_le_revenue_spread_capped_surplus
-- name    : AutobidInapprox.opt_le_revenue_spread_capped_surplus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:52:40.981456+00:00
-- url     : https://prove2.me/theorems/0cea2ed2-7a79-500b-9fdf-6068e1372651
-- title:
--   Spread $\kappa$: $\kappa\,\mathrm{OPT}\le(2\kappa-1)\,\mathrm{Rev}+\kappa\,\mathrm{cs}$
-- statement:
--   This result gives an equilibrium revenue guarantee with parameter $\kappa$, refined by the surplus of the autobidders at the multiplier cap.
--
--   **Setting.** Let $(m,x)$ be an autobidding equilibrium (Definition 2.1) of an instance without reserve prices, with nonnegative values and cap $M$, whose multipliers satisfy $m_i\le\kappa\,m_{i'}$ for all autobidders $i,i'$. Let $p_{ij}$ be the price paid by autobidder $i$ on item $j$.
--
--   **Claim.**
--
--   $$
--   \kappa\cdot\sup_{x^*}\mathrm{Wel}(x^*)\le(2\kappa-1)\,\mathrm{Rev}(m,x)+\kappa\sum_{i:\,m_i=M}\sum_jx_{ij}(v_{ij}-p_{ij}).
--   $$
--
--   **Consequence.** If the capped autobidders keep no surplus, the revenue is at least $\mathrm{OPT}/(2-1/\kappa)$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 Items 4-5 (p. 8), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Revenue guarantee up to the capped surplus, multiplier spread version** (Definition 2.1, Items 4-5,
p. 8, and Proposition 2.6, p. 9, with its proof in Section A.1, p. 26, of arXiv:2602.09110v1). In an
autobidding equilibrium `(m, x)` of a no-reserve instance with nonnegative values whose multipliers satisfy `m_i ≤ κ m_{i'}` for all `i, i'`,
writing `p_{ij}` for the price paid by `i` on item `j`,
`κ · sup Wel(x*) ≤ (2κ − 1) · Rev(m, x) + κ Σ_{i : m_i = M} Σ_j x_{ij} (v_{ij} − p_{ij})`. -/
theorem opt_le_revenue_spread_capped_surplus {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) (κ : ℝ) (hκ : ∀ i i', m i ≤ κ * m i') :
    κ * I.optAllocWelfare ≤
      (2 * κ - 1) * I.revenue m x + κ * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) := by
  sorry

end AutobidInapprox
