-- Prove2me | Theorems.hex_20.hex_69.Thm_AutobidInapprox_poa_multiplier_spread_capped_surplus
-- name    : AutobidInapprox.poa_multiplier_spread_capped_surplus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:29:14.923907+00:00
-- url     : https://prove2.me/theorems/206983db-439d-5ade-bdbe-2cf485af565f
-- title:
--   Spread $\kappa$: $\kappa\,\mathrm{OPT}+(\kappa-1)\,\mathrm{cs}\le(2\kappa-1)\mathrm{Wel}$
-- statement:
--   This result refines the price-of-anarchy bound by the surplus that the autobidders at the multiplier cap keep.
--
--   **Setting.** Let $(m,x)$ be an autobidding equilibrium (Definition 2.1) of an instance without reserve prices, with nonnegative values and cap $M$, whose multipliers satisfy $m_i\le\kappa\,m_{i'}$ for all autobidders $i,i'$ (a multiplier spread of at most $\kappa$). Let $p_{ij}$ be the price paid by autobidder $i$ on item $j$.
--
--   **Claim.**
--
--   $$
--   \kappa\cdot\sup_{x^*}\mathrm{Wel}(x^*)+(\kappa-1)\sum_{i:\,m_i=M}\sum_jx_{ij}(v_{ij}-p_{ij})\;\le\;(2\kappa-1)\,\mathrm{Wel}(x).
--   $$
--
--   Each capped autobidder's surplus is nonnegative by its RoS constraint, so dropping it recovers the bound $\kappa\,\mathrm{OPT}\le(2\kappa-1)\,\mathrm{Wel}$. The refinement shows that the bound can be attained only when the capped autobidders keep no surplus.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 Items 4-5 (p. 8), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Multiplier-spread price of anarchy with the capped surplus** (Definition 2.1, Items 4-5, p. 8,
and Proposition 2.6, p. 9, with its proof in Section A.1, p. 26, of arXiv:2602.09110v1). In an
autobidding equilibrium `(m, x)` of a no-reserve instance with nonnegative values whose multipliers
satisfy `m_i ≤ κ m_{i'}` for all `i, i'`,
`κ · sup_{x*} Wel(x*) + (κ - 1) Σ_{i : m_i = M} Σ_j x_{ij} (v_{ij} - p_{ij}) ≤ (2κ - 1) Wel(x)`. -/
theorem poa_multiplier_spread_capped_surplus {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) (κ : ℝ) (hκ : ∀ i i', m i ≤ κ * m i') :
    κ * I.optAllocWelfare + (κ - 1) * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) ≤
      (2 * κ - 1) * I.welfare x := by
  sorry

end AutobidInapprox
