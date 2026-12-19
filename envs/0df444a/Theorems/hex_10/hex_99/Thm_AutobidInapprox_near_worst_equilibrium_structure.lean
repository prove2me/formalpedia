-- Prove2me | Theorems.hex_10.hex_99.Thm_AutobidInapprox_near_worst_equilibrium_structure
-- name    : AutobidInapprox.near_worst_equilibrium_structure
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:09:09.707505+00:00
-- url     : https://prove2.me/theorems/10998784-41a9-52d8-9282-fa9dada402ae
-- title:
--   Structure of equilibria with $\mathrm{OPT}\ge(2-\varepsilon)\mathrm{Wel}$
-- statement:
--   This result describes what an autobidding equilibrium must look like when its welfare is close to the worst case allowed by the price-of-anarchy bound $2$ of Proposition 2.6.
--
--   Consider an instance without reserve prices, with multiplier cap $M$, a finite nonempty set $N$ of autobidders, a finite set $S$ of items and nonnegative values $v_{ij}\ge0$. Let $(m,x)$ be an autobidding equilibrium (Definition 2.1) with prices $p_{ij}$, and let $\varepsilon\in\mathbb R$ satisfy
--
--   $$
--   (2-\varepsilon)\,\mathrm{Wel}(x)\le\sup_{x^\ast}\mathrm{Wel}(x^\ast).
--   $$
--
--   Then:
--
--   1. the **overbidders** carry almost all of the welfare:
--   $$
--   \sum_{i:\,m_i>1}\sum_jx_{ij}v_{ij}\ge(1-\varepsilon)\,\mathrm{Wel}(x);
--   $$
--   2. the autobidders **at the cap** keep almost no surplus:
--   $$
--   \sum_{i:\,m_i=M}\sum_jx_{ij}(v_{ij}-p_{ij})\le\varepsilon\,\mathrm{Wel}(x);
--   $$
--   3. the **revenue** is almost the whole welfare: $\mathrm{Rev}(m,x)\ge(1-\varepsilon)\,\mathrm{Wel}(x)$.
--
--   So near-worst equilibria are those in which almost every unit of welfare goes to autobidders bidding above their values, and is almost entirely paid back as revenue. This is the regime exploited by the hardness reductions of Section 3.
--
--   **Formalization Note** No sign condition on $\varepsilon$ is needed. For $\varepsilon<0$ the hypothesis can hold only when $\mathrm{Wel}(x)=0$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Structure of equilibria near the price-of-anarchy bound** (Proposition 2.6, arXiv:2602.09110v1,
p. 9, with its proof in Section A.1, p. 26, and Definition 2.1, p. 8). Let `(m, x)` be an autobidding
equilibrium of a no-reserve instance with nonnegative values that is within `ε` of the worst case,
`(2 - ε) Wel(x) ≤ sup_{x*} Wel(x*)`. Then
1. the overbidders (`m_i > 1`) accrue welfare at least `(1 - ε) Wel(x)`;
2. the autobidders at the cap (`m_i = M`) keep total surplus `Σ_j x_{ij} (v_{ij} - p_{ij})` at most
   `ε Wel(x)`;
3. the revenue is at least `(1 - ε) Wel(x)`. -/
theorem near_worst_equilibrium_structure {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) (ε : ℝ)
    (hnear : (2 - ε) * I.welfare x ≤ I.optAllocWelfare) :
    (1 - ε) * I.welfare x ≤ ∑ i, (if 1 < m i then ∑ j, x i j * I.val i j else 0) ∧
    ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) ≤
      ε * I.welfare x ∧
    (1 - ε) * I.welfare x ≤ I.revenue m x := by
  sorry

end AutobidInapprox
