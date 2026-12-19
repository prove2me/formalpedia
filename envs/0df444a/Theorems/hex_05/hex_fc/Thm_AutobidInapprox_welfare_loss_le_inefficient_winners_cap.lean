-- Prove2me | Theorems.hex_05.hex_fc.Thm_AutobidInapprox_welfare_loss_le_inefficient_winners_cap
-- name    : AutobidInapprox.welfare_loss_le_inefficient_winners_cap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:13:18.674746+00:00
-- url     : https://prove2.me/theorems/05fcefed-7fc8-51e8-960d-c853dad25c61
-- title:
--   $M(\mathrm{OPT}-\mathrm{Wel})\le(M-1)\cdot$ welfare of the inefficient winners
-- statement:
--   This result refines both the price-of-anarchy bound of Proposition 2.6 and its cap-dependent form $M\cdot\mathrm{OPT}\le(2M-1)\,\mathrm{Wel}(x)$.
--
--   Consider an instance without reserve prices, with multiplier cap $M$ (Definition 2.1), a finite nonempty set $N$ of autobidders, a finite set $S$ of items and nonnegative values $v_{ij}\ge0$. For each item $j$, let $v^\star_j=\max_{i'}v_{i'j}$. Let $(m,x)$ be an autobidding equilibrium. Call $i$ an **inefficient winner** if $x_{ij}>0$ for some item $j$ with $v_{ij}<v^\star_j$, and let $W$ be the set of inefficient winners. Then
--
--   $$
--   M\Bigl(\sup_{x^\ast}\mathrm{Wel}(x^\ast)-\mathrm{Wel}(x)\Bigr)\;\le\;(M-1)\sum_{i\in W}\ \sum_{j\in S}x_{ij}\,v_{ij}.
--   $$
--
--   Two special cases are worth noting:
--
--   1. Since $W\subseteq N$, the bound implies $M\cdot\mathrm{OPT}\le(2M-1)\,\mathrm{Wel}(x)$, the price-of-anarchy bound $2-\tfrac1M$.
--   2. The welfare loss is at most a $(1-\tfrac1M)$ fraction of the welfare accrued by the inefficient winners alone. This is a smaller quantity whenever some autobidders win only items on which they hold the top value.
--
--   **Formalization Note** The cap $M$ is the instance field `I.M`, the upper bound on multipliers in Definition 2.1.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Welfare loss is at most `(1 - 1/M)` times the welfare of the inefficient winners** (a
refinement of Proposition 2.6, arXiv:2602.09110v1, p. 9, and its proof in Section A.1, p. 26, using
the multiplier cap `M` of Definition 2.1, p. 8). In an autobidding equilibrium `(m, x)` of a
no-reserve instance with nonnegative values, call `i` an *inefficient winner* if `x_{ij} > 0` for
some item `j` with `v_{ij} < max_{i'} v_{i'j}`. Then
`M (sup_{x*} Wel(x*) - Wel(x)) ≤ (M - 1) Σ_{i inefficient winner} Σ_j x_{ij} v_{ij}`. -/
theorem welfare_loss_le_inefficient_winners_cap {N S : Type} [Fintype N] [Fintype S]
    [Nonempty N] (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) :
    I.M * (I.optAllocWelfare - I.welfare x) ≤
      (I.M - 1) * ∑ i, (if ∃ j, 0 < x i j ∧
          I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then ∑ j, x i j * I.val i j else 0) := by
  sorry

end AutobidInapprox
