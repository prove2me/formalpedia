-- Prove2me | Theorems.hex_48.hex_0a.Thm_AutobidInapprox_ratio_ge_iff
-- name    : AutobidInapprox.ratio_ge_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:23:53.619029+00:00
-- url     : https://prove2.me/theorems/480a4f23-59af-5c32-884a-1dad4e5973f6
-- title:
--   The cumulative ratio condition $r^{(t)}_i\ge 1+s$ in real terms
-- statement:
--   Let $(m^{(t)},x^{(t)})_{t\ge1}$ be a sequence of multipliers and allocations, and fix an autobidder $i$ and a round $t$. Write
--
--   $$
--   V^{(t)}_i=\sum_{\tau=1}^{t}\sum_jx^{(\tau)}_{ij}v_{ij},\qquad P^{(t)}_i=\sum_{\tau=1}^{t}\sum_jx^{(\tau)}_{ij}p^{(\tau)}_{j}
--   $$
--
--   for $i$'s cumulative value and cumulative payment, and $r^{(t)}_i=V^{(t)}_i/P^{(t)}_i\in[0,\infty]$ for the cumulative value-to-payment ratio used in Definition 4.7. If $P^{(t)}_i>0$, then for every $s\ge0$
--
--   $$
--   r^{(t)}_i\ge1+s\iff V^{(t)}_i\ge(1+s)\,P^{(t)}_i .
--   $$
--
--   This turns the trigger condition of Item 3 of Definition 4.7, "the ratio stays at least $1+s$", into a linear inequality between cumulative value and cumulative payment, the form in which it is used in Lemma 4.8 and in the proof of Theorem 4.9.
--
--   **Formalization Note** The ratio is an extended nonnegative real (`ℝ≥0∞`), with a positive value over a zero payment equal to $\infty$. The positivity hypothesis on the payment excludes that case.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.7, Item 3 and the ratio r_i^(t) (p. 21)

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical

namespace AutobidInapprox
/-- **The ratio condition in real terms** (Definition 4.7, Item 3, arXiv:2602.09110v1, p. 21). If
autobidder `i`'s cumulative payment `P = Σ_{τ ≤ t} Σ_j x^{(τ)}_{ij} p^{(τ)}_j` after `t` rounds is
positive, then for every `s ≥ 0` the cumulative value-to-payment ratio satisfies `r^{(t)}_i ≥ 1 + s`
if and only if the cumulative value `V = Σ_{τ ≤ t} Σ_j x^{(τ)}_{ij} v_{ij}` satisfies
`V ≥ (1 + s) P`. -/
theorem ratio_ge_iff {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (i : N) (t : ℕ) (s : ℝ) (hs : 0 ≤ s)
    (hP : 0 < I.cumPayment m x i t) :
    ENNReal.ofReal (1 + s) ≤ I.ratio m x i t ↔
      (1 + s) * I.cumPayment m x i t ≤ I.cumValue x i t := by
  sorry

end AutobidInapprox
