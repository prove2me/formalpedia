-- Prove2me | Theorems.hex_10.hex_ec.Thm_AutobidInapprox_sbe_equilibrium_revenue_range
-- name    : AutobidInapprox.sbe_equilibrium_revenue_range
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:21:12.584153+00:00
-- url     : https://prove2.me/theorems/10ecd6f4-69e9-59bc-9b4b-9e8805c7266e
-- title:
--   Equilibrium revenues of the price-of-anarchy instance fill $[1,1+\varepsilon]$
-- statement:
--   Fix $0<\varepsilon\le1$ and consider the price-of-anarchy instance of Proposition 2.6: two autobidders and two items, values $v_{0\cdot}=(1,\varepsilon)$ and $v_{1\cdot}=(0,1)$, cap $M=2/\varepsilon$, and no reserve prices. Then the set of revenues of autobidding equilibria (Definition 2.1) is exactly
--
--   $$
--   \{\mathrm{Rev}(m,x) : (m,x)\text{ is an autobidding equilibrium}\}=[\,1,\;1+\varepsilon\,].
--   $$
--
--   In every equilibrium autobidder $0$ wins both items, paying nothing for item $0$ and autobidder $1$'s bid $m_1$ for item $1$. So the revenue is $m_1$, which lies in $[1,1+\varepsilon]$ by the multiplier range and autobidder $0$'s RoS constraint. Conversely, for each $r\in[1,1+\varepsilon]$ the multipliers $(2/\varepsilon,\,r)$, with both items allocated to autobidder $0$, form an equilibrium of revenue $r$.
--
--   Equilibria of this instance therefore all have the same welfare $1+\varepsilon$, but their revenue ranges over a whole interval. The revenue-maximizing equilibrium extracts the full welfare as revenue, while the worst one extracts only the fraction $1/(1+\varepsilon)$ of it.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Proposition 2.6 (p. 7)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Equilibrium revenues of the price-of-anarchy instance** (Definition 2.1 and Proposition 2.6,
arXiv:2602.09110v1, pp. 7-8). For `0 < ε ≤ 1` consider two autobidders and two items with values
`(1, ε)` and `(0, 1)`, cap `M = 2/ε` and no reserve prices. The set of revenues of autobidding
equilibria is exactly the interval `[1, 1 + ε]`. -/
theorem sbe_equilibrium_revenue_range (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let I : Instance (Fin 2) (Fin 2) :=
      { val := ![![1, ε], ![0, 1]], M := 2 / ε, reserve := fun _ => 0, signal := fun _ _ => 0 }
    {r : ℝ | ∃ m x, I.IsEquilibrium m x ∧ r = I.revenue m x} = Set.Icc 1 (1 + ε) := by
  sorry

end AutobidInapprox
