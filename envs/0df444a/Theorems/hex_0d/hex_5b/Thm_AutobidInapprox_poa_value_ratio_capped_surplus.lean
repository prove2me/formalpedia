-- Prove2me | Theorems.hex_0d.hex_5b.Thm_AutobidInapprox_poa_value_ratio_capped_surplus
-- name    : AutobidInapprox.poa_value_ratio_capped_surplus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:29:30.378185+00:00
-- url     : https://prove2.me/theorems/0d5b9072-1c28-569e-9a9a-ea3922b4e92f
-- title:
--   Value ratio $\rho$: $\rho\,\mathrm{OPT}+(\rho-1)\,\mathrm{cs}\le(2\rho-1)\mathrm{Wel}$
-- statement:
--   This result refines the price-of-anarchy bound by the surplus that the autobidders at the multiplier cap keep.
--
--   **Setting.** Let $(m,x)$ be an autobidding equilibrium (Definition 2.1) of an instance without reserve prices, with nonnegative values and cap $M$, such that on every item any two values are within a factor $\rho\ge1$, i.e. $v_{i'j}\le\rho\,v_{ij}$ whenever $v_{ij}>0$. Let $p_{ij}$ be the price paid by autobidder $i$ on item $j$.
--
--   **Claim.**
--
--   $$
--   \rho\cdot\sup_{x^*}\mathrm{Wel}(x^*)+(\rho-1)\sum_{i:\,m_i=M}\sum_jx_{ij}(v_{ij}-p_{ij})\;\le\;(2\rho-1)\,\mathrm{Wel}(x).
--   $$
--
--   Each capped autobidder's surplus is nonnegative by its RoS constraint, so dropping it recovers the bound $\rho\,\mathrm{OPT}\le(2\rho-1)\,\mathrm{Wel}$. The refinement shows that the bound can be attained only when the capped autobidders keep no surplus.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 Items 4-5 (p. 8), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Value-ratio price of anarchy with the capped surplus** (Definition 2.1, Items 4-5, p. 8, and
Proposition 2.6, p. 9, with its proof in Section A.1, p. 26, of arXiv:2602.09110v1). In an
autobidding equilibrium `(m, x)` of a no-reserve instance with nonnegative values such that, on every
item, any two values are within a factor `ρ ≥ 1` (`v_{i'j} ≤ ρ v_{ij}` whenever `v_{ij} > 0`),
`ρ · sup_{x*} Wel(x*) + (ρ - 1) Σ_{i : m_i = M} Σ_j x_{ij} (v_{ij} - p_{ij}) ≤ (2ρ - 1) Wel(x)`. -/
theorem poa_value_ratio_capped_surplus {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) (ρ : ℝ) (hρ1 : 1 ≤ ρ)
    (hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) :
    ρ * I.optAllocWelfare + (ρ - 1) * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) ≤
      (2 * ρ - 1) * I.welfare x := by
  sorry

end AutobidInapprox
