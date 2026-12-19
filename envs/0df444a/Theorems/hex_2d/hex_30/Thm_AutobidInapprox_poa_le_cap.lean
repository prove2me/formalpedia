-- Prove2me | Theorems.hex_2d.hex_30.Thm_AutobidInapprox_poa_le_cap
-- name    : AutobidInapprox.poa_le_cap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:13:51.617311+00:00
-- url     : https://prove2.me/theorems/2d305033-c43f-50a4-968e-17ad4b004ca4
-- title:
--   The price of anarchy is at most the multiplier cap: $\mathrm{OPT}\le M\cdot\mathrm{Wel}(x)$
-- statement:
--   Let $I$ be an instance with at least one autobidder, nonnegative values, no reserve prices, and multiplier cap $M$. Every autobidding equilibrium $(m,x)$ (Definition 2.1) satisfies
--
--   $$
--   \sup_{x^*}\mathrm{Wel}(x^*)\;\le\;M\cdot\mathrm{Wel}(x).
--   $$
--
--   Combined with Proposition 2.6, the price of anarchy (2) of autobidding equilibria is at most $\min\{2,M\}$. The cap-dependent bound is the stronger one when $M<2$, and for $M=1$ it says that every equilibrium is optimal.
--
--   Every winner of an item is a top bidder, and multipliers lie in $[1,M]$. A winner $w$ of item $j$ therefore satisfies
--
--   $$
--   M\,v_{wj}\ge m_wv_{wj}\ge m_{i^*}v_{i^*j}\ge v_{i^*j}=\max_iv_{ij},
--   $$
--
--   so every unit of every item is won by an autobidder whose value is at least a $1/M$ fraction of the top value.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), price of anarchy (2) and Proposition 2.6 (p. 9)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The price of anarchy is at most the multiplier cap** (Definition 2.1 and the price of anarchy
(2), arXiv:2602.09110v1, pp. 8-9; a cap-dependent companion of Proposition 2.6). On an instance with
nonnegative values, no reserve prices and at least one autobidder, every autobidding equilibrium
`(m, x)` satisfies `sup_{x*} Wel(x*) ≤ M · Wel(x)`. Together with Proposition 2.6 the price of
anarchy is at most `min(2, M)`; for `M = 1` every equilibrium is optimal. -/
theorem poa_le_cap {N S : Type} [Fintype N] [Fintype S] [Nonempty N] (I : Instance N S)
    (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ) (x : N → S → ℝ)
    (heq : I.IsEquilibrium m x) :
    I.optAllocWelfare ≤ I.M * I.welfare x := by
  sorry

end AutobidInapprox
