-- Prove2me | Theorems.hex_1d.hex_af.Thm_AutobidInapprox_seq_poa_value_ratio
-- name    : AutobidInapprox.seq_poa_value_ratio
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:20:13.419877+00:00
-- url     : https://prove2.me/theorems/1daf412f-1938-5b0f-a915-0b8cdb96ec2d
-- title:
--   Sequences on instances with per-item value ratio $\rho$ are $(2-1/\rho)$-approximate up to slack
-- statement:
--   Let $I$ be an instance with nonnegative values and at least one autobidder. Suppose that on every item the values are within a factor $\rho\ge1$ of every positive value: $v_{i'j}\le\rho\,v_{ij}$ whenever $v_{ij}>0$. Let $(m^{(t)},x^{(t)})_{t=1}^T$ be a second-price sequence satisfying the $\beta$-approximate time-average RoS constraints (Definition 4.1), with average welfare $\overline{\mathrm{Wel}}$. Then
--
--   $$
--   \rho\cdot\sup_{x^*}\mathrm{Wel}(x^*)\;\le\;(2\rho-1)\,\overline{\mathrm{Wel}}+(\rho-1)\,|N|\,\beta .
--   $$
--
--   Up to the additive RoS slack, every such sequence is therefore a $(2-1/\rho)$-approximation of the optimal welfare, whatever multipliers the autobidders use. The hardness results of Section 4 (Theorems 4.5 and 4.9) must use instances whose values on some item differ by a large factor.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Learning sequences on instances with bounded per-item value ratio** (Definition 4.1,
arXiv:2602.09110v1, pp. 18-19, with the accounting of Proposition 2.6, p. 9 and Section A.1, p. 26).
On an instance with nonnegative values and at least one autobidder, suppose that on every item the
values are within a factor `ρ ≥ 1` of every positive value: `v_{i'j} ≤ ρ · v_{ij}` whenever
`v_{ij} > 0`. Then every second-price sequence of length `T` satisfying the `β`-approximate
time-average RoS constraints has
`ρ · sup_{x*} Wel(x*) ≤ (2ρ − 1) · SeqWel + (ρ − 1) · |N| · β`. -/
theorem seq_poa_value_ratio {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (β : ℝ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hseq : I.IsSecondPriceSeq T β m x) (ρ : ℝ)
    (hρ1 : 1 ≤ ρ) (hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) :
    ρ * I.optAllocWelfare ≤
      (2 * ρ - 1) * I.seqWelfare T x + (ρ - 1) * (Fintype.card N : ℝ) * β := by
  sorry

end AutobidInapprox
