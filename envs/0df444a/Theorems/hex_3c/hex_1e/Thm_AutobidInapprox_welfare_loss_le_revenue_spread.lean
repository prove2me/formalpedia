-- Prove2me | Theorems.hex_3c.hex_1e.Thm_AutobidInapprox_welfare_loss_le_revenue_spread
-- name    : AutobidInapprox.welfare_loss_le_revenue_spread
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:20:29.421711+00:00
-- url     : https://prove2.me/theorems/3c1ea9c1-e03c-5bc3-a869-2c165d85b349
-- title:
--   Welfare loss at most $(1-1/\kappa)$ times revenue under multiplier spread $\kappa$
-- statement:
--   Let $I$ be an instance with at least one autobidder, nonnegative values, and no reserve prices. Let $(m,x)$ be an autobidding equilibrium (Definition 2.1) whose multipliers have spread at most $\kappa$, meaning $m_i\le\kappa m_{i'}$ for all autobidders $i,i'$. Then
--
--   $$
--   \kappa\Bigl(\sup_{x^*}\mathrm{Wel}(x^*)-\mathrm{Wel}(x)\Bigr)\;\le\;(\kappa-1)\cdot\mathrm{Rev}(m,x).
--   $$
--
--   So the welfare lost at equilibrium is at most a $(1-1/\kappa)$ fraction of the revenue. This refines the bound $M(\mathrm{OPT}-\mathrm{Wel})\le(M-1)\mathrm{Rev}$ in terms of the cap, since the spread of multipliers in $[1,M]$ never exceeds $M$. If all multipliers are equal, the equilibrium loses no welfare at all. The bound is attained by the two-item instance with values $\begin{pmatrix}1/M&1-1/M\\1&0\end{pmatrix}$ and multipliers $(M,1)$, which have spread $\kappa=M$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Welfare loss versus revenue under multiplier spread `κ`** (refinement of the argument of
Proposition 2.6, arXiv:2602.09110v1, p. 9 and Section A.1, p. 26). On an instance with nonnegative
values, no reserve prices and at least one autobidder, let `(m, x)` be an autobidding equilibrium
whose multipliers satisfy `m_i ≤ κ · m_{i'}` for all autobidders `i, i'`. Then
`κ · (sup_{x*} Wel(x*) − Wel(x)) ≤ (κ − 1) · Rev(m, x)`. -/
theorem welfare_loss_le_revenue_spread {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) (κ : ℝ) (hκ : ∀ i i', m i ≤ κ * m i') :
    κ * (I.optAllocWelfare - I.welfare x) ≤ (κ - 1) * I.revenue m x := by
  sorry

end AutobidInapprox
