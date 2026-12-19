-- Prove2me | Theorems.hex_1b.hex_f3.Thm_AutobidInapprox_cum_succ
-- name    : AutobidInapprox.cum_succ
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:26:52.499734+00:00
-- url     : https://prove2.me/theorems/1bf34c3a-1dcc-52cb-b18b-1850be0e2099
-- title:
--   Cumulative value and payment: one-step recursion and monotonicity
-- statement:
--   Let $(m^{(t)},x^{(t)})_{t\ge1}$ be a sequence of multipliers and allocations, and fix an autobidder $i$. Write
--
--   $$
--   V^{(t)}_i=\sum_{\tau=1}^{t}\sum_jx^{(\tau)}_{ij}v_{ij},\qquad P^{(t)}_i=\sum_{\tau=1}^{t}\sum_jx^{(\tau)}_{ij}p^{(\tau)}_{j}
--   $$
--
--   for $i$'s cumulative value and cumulative payment after $t$ rounds, with $V^{(0)}_i=P^{(0)}_i=0$. Here $p^{(\tau)}_j=\max_{i'\neq i}m^{(\tau)}_{i'}v_{i'j}$ (and $0$ without competitors). Then:
--
--   1. $V^{(t+1)}_i=V^{(t)}_i+\sum_jx^{(t+1)}_{ij}v_{ij}$ and $P^{(t+1)}_i=P^{(t)}_i+\sum_jx^{(t+1)}_{ij}p^{(t+1)}_j$ for every $t$;
--   2. if all allocations $x^{(t)}_{ij}$ and values $v_{ij}$ are nonnegative, then $t\mapsto V^{(t)}_i$ and $t\mapsto P^{(t)}_i$ are nondecreasing and nonnegative.
--
--   These are the bookkeeping identities behind the cumulative ratios $r^{(t)}_i=V^{(t)}_i/P^{(t)}_i$ of Definition 4.7. They are used when analysing update rules $m^{(t+1)}_i=\psi_i(r^{(t)}_i)$ as in Lemma 4.8.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.7 (cumulative ratio r_i^(t), p. 21) and Lemma 4.8 (p. 22)

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical

namespace AutobidInapprox
/-- **Cumulative value and payment: recursion and monotonicity** (Definition 4.7 and Lemma 4.8,
arXiv:2602.09110v1, pp. 21-22). For every autobidder `i` and round `t`,
`V^{(t+1)}_i = V^{(t)}_i + Σ_j x^{(t+1)}_{ij} v_{ij}` and
`P^{(t+1)}_i = P^{(t)}_i + Σ_j x^{(t+1)}_{ij} p^{(t+1)}_j`; if allocations and values are
nonnegative, both cumulative quantities are nonnegative and nondecreasing in `t`. -/
theorem cum_succ {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (i : N) :
    (∀ t, I.cumValue x i (t + 1) = I.cumValue x i t + ∑ j, x (t + 1) i j * I.val i j) ∧
    (∀ t, I.cumPayment m x i (t + 1) =
      I.cumPayment m x i t + ∑ j, x (t + 1) i j * I.highestOther (m (t + 1)) i j) ∧
    ((∀ t j, 0 ≤ x t i j) → (∀ j, 0 ≤ I.val i j) →
      Monotone (I.cumValue x i) ∧ Monotone (I.cumPayment m x i) ∧
      ∀ t, 0 ≤ I.cumValue x i t ∧ 0 ≤ I.cumPayment m x i t) := by
  sorry

end AutobidInapprox
