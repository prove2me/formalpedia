-- Prove2me | Theorems.hex_39.hex_d4.Thm_AutobidInapprox_seq_welfare_loss_le_overbidders_welfare
-- name    : AutobidInapprox.seq_welfare_loss_le_overbidders_welfare
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:36:34.343696+00:00
-- url     : https://prove2.me/theorems/39d4bccb-b9d8-51af-8c8d-e8e9eb3e1835
-- title:
--   Sequences: welfare loss is at most the overbidders' average welfare plus slack
-- statement:
--   This is the sequence analogue, under Definition 4.1, of the overbidder refinement of Proposition 2.6.
--
--   Let $N$ be a finite nonempty set of autobidders and $S$ a finite set of items, with nonnegative values $v_{ij}\ge0$. Let $(m^{(t)},x^{(t)})_{t=1}^T$ be a second-price sequence satisfying the $\beta$-approximate time-average RoS constraints, with $\beta\ge0$. Call $i$ an **overbidder** if $m^{(t)}_i>1$ in at least one round $t\in\{1,\dots,T\}$, and let $O$ be the set of overbidders. Then
--
--   $$
--   \sup_{x^\ast}\mathrm{Wel}(x^\ast)-\frac1T\sum_{t=1}^T\mathrm{Wel}(x^{(t)})\;\le\;\sum_{i\in O}\Bigl(\frac1T\sum_{t=1}^T\sum_{j\in S}x^{(t)}_{ij}v_{ij}+\beta\Bigr).
--   $$
--
--   In particular, if every autobidder keeps its multiplier at $1$ throughout (truthful bidding), the sequence attains the optimal welfare on average. In the hard instances of Theorems 4.5 and 4.9, every unit of welfare loss must be paid for by autobidders that raise their multipliers above $1$ at some point.
--
--   **Formalization Note** The sequence is `IsSecondPriceSeq T β`. The hypothesis $\beta\ge0$ ensures that adding non-inefficient overbidders to the sum does not decrease it.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19) with Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **For sequences, welfare loss is at most the overbidders' average welfare plus slack**
(Definition 4.1, arXiv:2602.09110v1, pp. 18-19, with the accounting of Proposition 2.6, p. 9, and
Section A.1, p. 26). Let `(m^{(t)}, x^{(t)})_{t=1}^T` be a second-price sequence satisfying the
`β`-approximate time-average RoS constraints with `β ≥ 0`, on an instance with nonnegative values.
Then `sup_{x*} Wel(x*) - (1/T) Σ_t Wel(x^{(t)})` is at most the sum, over the autobidders `i` with
`m^{(t)}_i > 1` in some round `t ∈ [T]`, of `(1/T) Σ_t Σ_j x^{(t)}_{ij} v_{ij} + β`. In particular, a
sequence in which every multiplier always equals `1` has optimal average welfare. -/
theorem seq_welfare_loss_le_overbidders_welfare {N S : Type} [Fintype N] [Fintype S]
    [Nonempty N] (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (β : ℝ) (hβ : 0 ≤ β)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hseq : I.IsSecondPriceSeq T β m x) :
    I.optAllocWelfare - I.seqWelfare T x ≤
      ∑ i, (if ∃ t ∈ Finset.Icc 1 T, 1 < m t i
        then (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j + β else 0) := by
  sorry

end AutobidInapprox
