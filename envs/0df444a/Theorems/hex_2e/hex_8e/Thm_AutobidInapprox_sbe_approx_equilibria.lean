-- Prove2me | Theorems.hex_2e.hex_8e.Thm_AutobidInapprox_sbe_approx_equilibria
-- name    : AutobidInapprox.sbe_approx_equilibria
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:15:24.697565+00:00
-- url     : https://prove2.me/theorems/2e8e9e52-4808-549b-b105-c825a525b18c
-- title:
--   Every approximate equilibrium of the price-of-anarchy instance has welfare $1+\varepsilon$
-- statement:
--   Fix $0<\varepsilon\le1$ and consider the instance with two autobidders and two items, values $v_{0\cdot}=(1,\varepsilon)$ and $v_{1\cdot}=(0,1)$, cap $M=2/\varepsilon$, and no reserve prices. Its optimal welfare is $2$, and every exact autobidding equilibrium has welfare $1+\varepsilon$.
--
--   Let $0\le\beta<1/2$ satisfy
--
--   $$
--   1+\beta\le(1+\varepsilon)(1-\beta)^2 .
--   $$
--
--   Then **every** $\beta$-approximate autobidding equilibrium $(m,x)$ (Definition 2.5) also has welfare exactly
--
--   $$
--   \mathrm{Wel}(x)=1+\varepsilon .
--   $$
--
--   So the price-of-anarchy instance is robust to the relaxation of Definition 2.5. With approximately maximal pacing, approximate RoS and near-top winning, item $1$ still goes entirely to autobidder $0$: autobidder $1$ cannot afford autobidder $0$'s bid, and autobidder $0$, being nearly paced, must win item $1$ to account for its free value from item $0$. The ratio $\mathrm{OPT}/\mathrm{Wel}=2/(1+\varepsilon)$ is unchanged, in contrast with second-price sequences satisfying the time-average RoS constraints, which reach welfare $\mathrm{OPT}$ on this instance.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.5 (p. 9), Proposition 2.6 (p. 7)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Approximate equilibria of the price-of-anarchy instance are no better than exact ones**
(Definition 2.5 and Proposition 2.6, arXiv:2602.09110v1, pp. 7-9). For `0 < ε ≤ 1` consider two
autobidders and two items with values `(1, ε)` and `(0, 1)`, cap `M = 2/ε` and no reserve prices.
If `0 ≤ β < 1/2` and `1 + β ≤ (1 + ε)(1 − β)²`, then every `β`-approximate autobidding equilibrium
has welfare exactly `1 + ε`, while the optimal welfare is `2`. -/
theorem sbe_approx_equilibria (ε β : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 ≤ β) (hβ : β < 1 / 2)
    (hβε : 1 + β ≤ (1 + ε) * (1 - β) ^ 2) :
    let I : Instance (Fin 2) (Fin 2) :=
      { val := ![![1, ε], ![0, 1]], M := 2 / ε, reserve := fun _ => 0, signal := fun _ _ => 0 }
    ∀ m x, I.IsApproxEquilibrium β m x → I.welfare x = 1 + ε := by
  sorry

end AutobidInapprox
