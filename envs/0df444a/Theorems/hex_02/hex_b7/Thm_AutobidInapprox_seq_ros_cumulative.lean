-- Prove2me | Theorems.hex_02.hex_b7.Thm_AutobidInapprox_seq_ros_cumulative
-- name    : AutobidInapprox.seq_ros_cumulative
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:24:52.189759+00:00
-- url     : https://prove2.me/theorems/02b752b7-962a-5411-8695-53b7a165e387
-- title:
--   Time-average RoS as a cumulative deficit bound $V^{(T)}_i\ge P^{(T)}_i-\beta T$
-- statement:
--   Let $(m^{(t)},x^{(t)})_{t\ge1}$ be a sequence of multipliers and allocations, $T\ge1$ a number of rounds, $\beta\in\mathbb R$ a slack and $i$ an autobidder. With the cumulative value and payment after $T$ rounds,
--
--   $$
--   V^{(T)}_i=\sum_{t=1}^{T}\sum_jx^{(t)}_{ij}v_{ij},\qquad P^{(T)}_i=\sum_{t=1}^{T}\sum_jx^{(t)}_{ij}p^{(t)}_{j},
--   $$
--
--   autobidder $i$'s $\beta$-approximate time-average RoS constraint (Definition 4.1, Item 4)
--
--   $$
--   \frac1T V^{(T)}_i\ \ge\ \frac1T P^{(T)}_i-\beta
--   $$
--
--   holds if and only if
--
--   $$
--   V^{(T)}_i\ \ge\ P^{(T)}_i-\beta T .
--   $$
--
--   So the time-average constraint allows a cumulative RoS deficit of at most $\beta T$, growing linearly in the horizon. This is the form used when the paper counts bad rounds in the soundness argument of Theorem 4.5 (Lemma 4.3 and Corollary 4.4). It also connects Definition 4.1 with the cumulative ratios $r^{(t)}_i=V^{(t)}_i/P^{(t)}_i$ of Definition 4.7.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1, Item 4 (p. 19) and the cumulative quantities of Definition 4.7 (p. 21)

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical

namespace AutobidInapprox
/-- **Time-average RoS in cumulative form** (Definition 4.1, Item 4, and the cumulative quantities
of Definition 4.7, arXiv:2602.09110v1, pp. 18-21). For `T ≥ 1`, autobidder `i`'s `β`-approximate
time-average RoS constraint
`(1/T) Σ_t Σ_j x^{(t)}_{ij} v_{ij} ≥ (1/T) Σ_t Σ_j x^{(t)}_{ij} p^{(t)}_j − β`
holds if and only if its cumulative value and cumulative payment after `T` rounds satisfy
`V^{(T)}_i ≥ P^{(T)}_i − β T`. -/
theorem seq_ros_cumulative {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (T : ℕ)
    (hT : 1 ≤ T) (β : ℝ) (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (i : N) :
    ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j ≥
      (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.highestOther (m t) i j - β) ↔
      I.cumPayment m x i T - β * T ≤ I.cumValue x i T := by
  sorry

end AutobidInapprox
