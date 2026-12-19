-- Prove2me | Theorems.hex_03.hex_1f.Thm_AutobidInapprox_equilibria_seq_bounds
-- name    : AutobidInapprox.equilibria_seq_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:35:03.97636+00:00
-- url     : https://prove2.me/theorems/031ff43f-962e-5edc-87c1-209b205f394a
-- title:
--   A sequence of autobidding equilibria has welfare and revenue within the single-shot equilibrium range
-- statement:
--   Let $I$ be an instance of parallel second-price auctions without reserve prices, with nonnegative values and multiplier cap $M\ge 1$. Let $T\ge 1$ and let $(m^{(t)},x^{(t)})_{t=1}^{T}$ be a sequence in which **every round** $(m^{(t)},x^{(t)})$ is an autobidding equilibrium. Write
--
--   $$
--   \overline{\mathrm{Wel}}=\frac1T\sum_{t=1}^{T}\mathrm{Wel}(x^{(t)}),\qquad \overline{\mathrm{Rev}}=\frac1T\sum_{t=1}^{T}\mathrm{Rev}(m^{(t)},x^{(t)})
--   $$
--
--   for the sequence welfare and revenue (Section 4). Then there are autobidding equilibria $(m_1,x_1)$, $(m_2,x_2)$ with
--
--   $$
--   \mathrm{Wel}(x_1)\le\overline{\mathrm{Wel}}\le\mathrm{Wel}(x_2),
--   $$
--
--   and autobidding equilibria $(m_1',x_1')$, $(m_2',x_2')$ with
--
--   $$
--   \mathrm{Rev}(m_1',x_1')\le\overline{\mathrm{Rev}}\le\mathrm{Rev}(m_2',x_2').
--   $$
--
--   In words: repeating exact equilibria (for instance, along the sequence produced by Definition 4.1 with zero slack) never achieves welfare or revenue outside the range already spanned by single-shot equilibria. Hence the sequential objectives of Section 4, restricted to sequences of exact equilibria, attain exactly the values in the single-shot equilibrium range; any gain from sequences must come from rounds that are not themselves equilibria.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 and objectives of Sections 2 and 4 (pp. 7, 19)

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **A sequence of equilibria stays within the equilibrium range** (Definition 4.1 and the
objectives of Sections 2 and 4, arXiv:2602.09110v1, pp. 7, 19). On an instance without reserve
prices, with nonnegative values and cap `M ≥ 1`, let `T ≥ 1` and let every round `t = 1, …, T` be an
autobidding equilibrium. Then the average welfare (resp. revenue) of the sequence lies between the
smallest and the largest welfare (resp. revenue) of an autobidding equilibrium. -/
theorem equilibria_seq_bounds {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (hV : I.Valid) (hNR : I.NoReserve) (T : ℕ) (hT : 1 ≤ T) (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ)
    (h : ∀ t ∈ Finset.Icc 1 T, I.IsEquilibrium (m t) (x t)) :
    (∃ m₁ x₁ m₂ x₂, I.IsEquilibrium m₁ x₁ ∧ I.IsEquilibrium m₂ x₂ ∧
      I.welfare x₁ ≤ I.seqWelfare T x ∧ I.seqWelfare T x ≤ I.welfare x₂) ∧
    (∃ m₁ x₁ m₂ x₂, I.IsEquilibrium m₁ x₁ ∧ I.IsEquilibrium m₂ x₂ ∧
      I.revenue m₁ x₁ ≤ I.seqRevenue T m x ∧ I.seqRevenue T m x ≤ I.revenue m₂ x₂) := by
  sorry

end AutobidInapprox
