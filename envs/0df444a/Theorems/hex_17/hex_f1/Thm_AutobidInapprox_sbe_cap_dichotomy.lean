-- Prove2me | Theorems.hex_17.hex_f1.Thm_AutobidInapprox_sbe_cap_dichotomy
-- name    : AutobidInapprox.sbe_cap_dichotomy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:23:28.422714+00:00
-- url     : https://prove2.me/theorems/17f123f3-96cf-5daf-9bb4-e773f2e89cf3
-- title:
--   Price-of-anarchy instance: equilibria are optimal iff $M\varepsilon<1$ (dichotomy at the multiplier cap)
-- statement:
--   Fix $0<\varepsilon\le1$ and a multiplier cap $M\ge1$. Consider two autobidders and two items with values $v_{0\cdot}=(1,\varepsilon)$ and $v_{1\cdot}=(0,1)$, and no reserve prices. The optimal welfare is $2$: item $0$ goes to autobidder $0$ and item $1$ to autobidder $1$.
--
--   1. If $M\varepsilon<1$, every autobidding equilibrium (Definition 2.1) is optimal:
--   $$
--   \mathrm{Wel}(x)=2 .
--   $$
--   2. If $M\varepsilon>1$, every autobidding equilibrium has
--   $$
--   \mathrm{Wel}(x)=1+\varepsilon .
--   $$
--
--   So the inefficiency in the price-of-anarchy example of Proposition 2.6, which uses $M=2/\varepsilon$, comes entirely from the multiplier cap. With a small cap, autobidder $0$ can never outbid autobidder $1$ on item $1$. With a large cap, autobidder $1$ cannot afford autobidder $0$'s bid on item $1$, and autobidder $0$ cannot be paced below the cap without winning item $1$. As $\varepsilon\to0$ the welfare in the second regime approaches half the optimum.
--
--
--   The boundary case $M\varepsilon=1$, where bids on item $1$ can tie, is not covered by this statement.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Proposition 2.6 (p. 7)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The multiplier cap drives the price of anarchy** (Definition 2.1 and Proposition 2.6,
arXiv:2602.09110v1, pp. 7-9). For `0 < ε ≤ 1` and a cap `M ≥ 1`, consider two autobidders and two
items with values `(1, ε)` and `(0, 1)` and no reserve prices (the optimal welfare is `2`).
1. If `M ε < 1`, every autobidding equilibrium has welfare `2`.
2. If `M ε > 1`, every autobidding equilibrium has welfare `1 + ε`. -/
theorem sbe_cap_dichotomy (ε M : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hM : 1 ≤ M) :
    let I : Instance (Fin 2) (Fin 2) :=
      { val := ![![1, ε], ![0, 1]], M := M, reserve := fun _ => 0, signal := fun _ _ => 0 }
    (M * ε < 1 → ∀ m x, I.IsEquilibrium m x → I.welfare x = 2) ∧
    (1 < M * ε → ∀ m x, I.IsEquilibrium m x → I.welfare x = 1 + ε) := by
  sorry

end AutobidInapprox
