-- Prove2me | Theorems.hex_25.hex_6a.Thm_AutobidInapprox_poa_cap_capped_surplus
-- name    : AutobidInapprox.poa_cap_capped_surplus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:14:16.682381+00:00
-- url     : https://prove2.me/theorems/256a1cc9-2f07-52ec-8468-33b6c21083ab
-- title:
--   $M\cdot\mathrm{OPT}+(M-1)\sum_{m_i=M}\mathrm{sur}_i\le(2M-1)\mathrm{Wel}$
-- statement:
--   This result combines two refinements of the price-of-anarchy bound of Proposition 2.6: the dependence on the multiplier cap $M$, and the surplus kept by autobidders at the cap.
--
--   Consider an instance without reserve prices, with multiplier cap $M\ge1$, a finite nonempty set $N$ of autobidders, a finite set $S$ of items and nonnegative values $v_{ij}\ge0$. Let $(m,x)$ be an autobidding equilibrium (Definition 2.1) with prices $p_{ij}$, and let $\mathrm{sur}_i=\sum_jx_{ij}(v_{ij}-p_{ij})\ge0$. Then
--
--   $$
--   M\cdot\sup_{x^\ast}\mathrm{Wel}(x^\ast)+(M-1)\sum_{i:\,m_i=M}\mathrm{sur}_i\;\le\;(2M-1)\,\mathrm{Wel}(x).
--   $$
--
--   Dropping the surplus term gives the price-of-anarchy bound $2-\tfrac1M$. The surplus term shows that this bound can be approached only by equilibria whose capped autobidders keep almost no surplus, that is, whose RoS constraints are nearly binding even though maximal pacing does not force them to be.
--
--   **Formalization Note** The capped set is encoded by the indicator `if m i = I.M`, and $p_{ij}$ is `price m i j`.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 Items 4-5 (p. 8), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Cap-dependent price of anarchy with the capped autobidders' surplus** (Definition 2.1,
Items 4-5, p. 8, and Proposition 2.6, p. 9, with its proof in Section A.1, p. 26, of
arXiv:2602.09110v1). In an autobidding equilibrium `(m, x)` of a no-reserve instance with
nonnegative values and cap `M`,
`M · sup_{x*} Wel(x*) + (M - 1) Σ_{i : m_i = M} Σ_j x_{ij} (v_{ij} - p_{ij}) ≤ (2M - 1) Wel(x)`.
This refines the bound `M · OPT ≤ (2M - 1) Wel(x)` by the surplus that the autobidders at the cap keep. -/
theorem poa_cap_capped_surplus {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) :
    I.M * I.optAllocWelfare +
      (I.M - 1) * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) ≤
      (2 * I.M - 1) * I.welfare x := by
  sorry

end AutobidInapprox
