-- Prove2me | Theorems.hex_0f.hex_ad.Thm_AutobidInapprox_seq_min_le_equilibrium
-- name    : AutobidInapprox.seq_min_le_equilibrium
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:31:05.075541+00:00
-- url     : https://prove2.me/theorems/0fadc89d-ed01-53c8-a611-b5b9e872ce07
-- title:
--   The minimal sequence revenue and welfare are at most every equilibrium's
-- statement:
--   Let $I$ be an instance of parallel second-price auctions without reserve prices, with a nonempty set $N$ of autobidders, nonnegative values $v_{ij}\ge0$ and multiplier cap $M\ge1$. Fix $T\ge1$ and $\beta\ge0$. Let $\mathrm{MIN}^{\mathrm{Rev}}_T(\beta)$ and $\mathrm{MIN}^{\mathrm{Wel}}_T(\beta)$ be the minimal average revenue and welfare of second-price sequences of length $T$ satisfying the $\beta$-approximate time-average RoS constraints (Definition 4.1). Then for every autobidding equilibrium $(m,x)$ (Definition 2.1),
--
--   $$
--   \mathrm{MIN}^{\mathrm{Rev}}_T(\beta)\le\mathrm{Rev}(m,x),\qquad \mathrm{MIN}^{\mathrm{Wel}}_T(\beta)\le\mathrm{Wel}(x).
--   $$
--
--   Together with the corresponding upper statement for optimal sequences, the range of sequence outcomes $[\mathrm{MIN}_T(\beta),\mathrm{OPT}_T(\beta)]$ contains the outcomes of all equilibria. So worst-case (price-of-anarchy) guarantees for second-price sequences imply the same guarantees for equilibria.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19); proof of Theorem 4.5 (p. 33)

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox
/-- **The worst sequence is no better than any equilibrium** (Definition 4.1 and the proof of
Theorem 4.5, arXiv:2602.09110v1, pp. 18-20, 33). On an instance without reserve prices, with at least
one autobidder, nonnegative values and cap `M ≥ 1`, for every `T ≥ 1` and `β ≥ 0` the minimal average
revenue (resp. welfare) over second-price sequences of length `T` satisfying the `β`-approximate
time-average RoS constraints is at most the revenue (resp. welfare) of every autobidding
equilibrium. -/
theorem seq_min_le_equilibrium {N S : Type} [Fintype N] [Fintype S] [Nonempty N] (I : Instance N S)
    (hV : I.Valid) (hNR : I.NoReserve) (T : ℕ) (hT : 1 ≤ T) (β : ℝ) (hβ : 0 ≤ β)
    (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x) :
    sInf {r | ∃ m x, I.IsSecondPriceSeq T β m x ∧ r = I.seqRevenue T m x} ≤ I.revenue m x ∧
      sInf {w | ∃ m x, I.IsSecondPriceSeq T β m x ∧ w = I.seqWelfare T x} ≤ I.welfare x := by
  sorry

end AutobidInapprox
