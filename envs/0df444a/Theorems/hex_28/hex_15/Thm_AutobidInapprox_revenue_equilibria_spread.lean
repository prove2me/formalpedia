-- Prove2me | Theorems.hex_28.hex_15.Thm_AutobidInapprox_revenue_equilibria_spread
-- name    : AutobidInapprox.revenue_equilibria_spread
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:28:46.764654+00:00
-- url     : https://prove2.me/theorems/28150e6b-4cec-53d7-8358-8af159ca2f53
-- title:
--   Equilibrium revenue spans $[\delta,1]$ while welfare stays $1$
-- statement:
--   This simple instance illustrates the "fundamental difference between liquid welfare and revenue in autobidding systems" that the paper draws after Theorem 1.4. Welfare-quality is bounded across all equilibria (price of anarchy $2$), while revenue across equilibria can vary by an unbounded factor.
--
--   Let $0<\delta\le1$ and $M\ge1/\delta$. Consider a single item and two autobidders without reserve prices: autobidder $0$ values the item at $1$ and autobidder $1$ values it at $\delta$. Then for every $b\in[1,1/\delta]$, the multipliers $\boldsymbol m=(M,b)$ with autobidder $0$ winning the whole item form an autobidding equilibrium, and
--
--   1. its welfare is $\mathrm{LWel}=1$;
--   2. its revenue is $\mathrm{Rev}=b\,\delta$.
--
--   Hence the equilibrium revenues of this instance fill the whole interval $[\delta,1]$. The ratio between the revenue-optimal and the revenue-worst equilibrium is at least $1/\delta$, which is unbounded as $\delta\to0$, even though every one of these equilibria is welfare-optimal.
--
--   The losing autobidder's multiplier $b$ is unconstrained by maximal pacing, since it wins nothing, as long as its bid $b\delta$ does not exceed the winner's value $1$. This is the freedom that the paper's revenue reductions exploit.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Section 1, discussion after Theorem 1.4 (p. 3: 'This stark contrast reveals a fundamental difference between liquid welfare and revenue in autobidding systems'); Definition 2.1

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

namespace AutobidInapprox

/-- **Equilibrium revenue is not pinned down, welfare is** (arXiv:2602.09110v1, p. 3, discussion after
Theorem 1.4: "a fundamental difference between liquid welfare and revenue"). For `0 < δ ≤ 1` and
`M ≥ 1/δ`, consider one item valued `1` by autobidder 0 and `δ` by autobidder 1. For every
`b ∈ [1, 1/δ]`, the multipliers `(M, b)` with autobidder 0 winning the item form an autobidding
equilibrium of welfare `1` and revenue `bδ`; so equilibrium revenues range over all of `[δ, 1]`. -/
theorem revenue_equilibria_spread (δ M b : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hM : 1 / δ ≤ M)
    (hb1 : 1 ≤ b) (hb : b ≤ 1 / δ) :
    let I : Instance (Fin 2) (Fin 1) :=
      { val := ![![1], ![δ]], M := M, reserve := fun _ => 0, signal := fun _ _ => 0 }
    I.Valid ∧ I.NoReserve ∧ I.IsEquilibrium ![M, b] ![![1], ![0]] ∧
      I.welfare ![![1], ![0]] = 1 ∧ I.revenue ![M, b] ![![1], ![0]] = b * δ := by sorry

end AutobidInapprox
