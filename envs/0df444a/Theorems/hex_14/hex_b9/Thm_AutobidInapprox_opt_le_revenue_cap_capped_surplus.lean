-- Prove2me | Theorems.hex_14.hex_b9.Thm_AutobidInapprox_opt_le_revenue_cap_capped_surplus
-- name    : AutobidInapprox.opt_le_revenue_cap_capped_surplus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:42:56.917309+00:00
-- url     : https://prove2.me/theorems/14b9eb30-137b-5ea3-9f6d-67f8fd5d64d9
-- title:
--   $M\,\mathrm{OPT}\le(2M-1)\,\mathrm{Rev}+M\,\mathrm{cs}$
-- statement:
--   This result is a revenue guarantee at autobidding equilibrium, refined by the surplus of the autobidders at the multiplier cap.
--
--   **Setting.** Let $(m,x)$ be an autobidding equilibrium (Definition 2.1) of an instance without reserve prices, with nonnegative values and cap $M$, and let $p_{ij}$ be the price paid by autobidder $i$ on item $j$.
--
--   **Claim.**
--
--   $$
--   M\cdot\sup_{x^*}\mathrm{Wel}(x^*)\;\le\;(2M-1)\,\mathrm{Rev}(m,x)+M\sum_{i:\,m_i=M}\sum_jx_{ij}(v_{ij}-p_{ij}).
--   $$
--
--   **Consequence.** If the autobidders at the cap keep no surplus, then
--
--   $$
--   \mathrm{Rev}\ge\frac{\mathrm{OPT}}{2-1/M}.
--   $$
--
--   So revenue can fall far below the optimal welfare only through the surplus retained by autobidders bidding at the cap.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 Items 4-5 (p. 8), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Revenue guarantee up to the capped surplus under cap `M`** (Definition 2.1, Items 4-5, p. 8,
and Proposition 2.6, p. 9, with its proof in Section A.1, p. 26, of arXiv:2602.09110v1). In an
autobidding equilibrium `(m, x)` of a no-reserve instance with nonnegative values and cap `M`,
writing `p_{ij}` for the price paid by `i` on item `j`,
`M · sup Wel(x*) ≤ (2M − 1) · Rev(m, x) + M Σ_{i : m_i = M} Σ_j x_{ij} (v_{ij} − p_{ij})`.
In particular, if the autobidders at the cap keep no surplus, the revenue is at least
`OPT / (2 − 1/M)`. -/
theorem opt_le_revenue_cap_capped_surplus {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) :
    I.M * I.optAllocWelfare ≤
      (2 * I.M - 1) * I.revenue m x + I.M * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) := by
  sorry

end AutobidInapprox
