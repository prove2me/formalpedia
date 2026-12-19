-- Prove2me | Theorems.hex_08.hex_67.Thm_AutobidInapprox_ratio_ge_one_iff
-- name    : AutobidInapprox.ratio_ge_one_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T15:40:20.769879+00:00
-- url     : https://prove2.me/theorems/0867bf81-867c-535b-b02e-20856f7edc2b
-- title:
--   $r^{(t)}_i\ge1$ iff nonnegative cumulative surplus (Lemma 4.8 proof)
-- statement:
--   The proof of Lemma 4.8 (p. 33) uses the equivalence
--
--   $$
--   r^{(t)}_i\ge 1\iff\sum_{\tau=1}^{t}\sum_{j=1}^{k}\bigl(x^{(\tau)}_{ij}v_{ij}-x^{(\tau)}_{ij}p^{(\tau)}_j\bigr)\ge0
--   $$
--
--   between the cumulative value-to-payment ratio and the cumulative RoS surplus. This theorem states it exactly, including the degenerate case $0/0$.
--
--   Let $V=\sum_{\tau\le t}\sum_j x^{(\tau)}_{ij}v_{ij}$ be autobidder $i$'s cumulative value after $t$ rounds, and let $P=\sum_{\tau\le t}\sum_j x^{(\tau)}_{ij}p^{(\tau)}_j\ge0$ be its cumulative payment. The ratio $r^{(t)}_i=V/P\in[0,\infty]$ follows the conventions of the definition ($a/0=\infty$ for $a>0$ and $0/0=0$). Then
--
--   $$
--   r^{(t)}_i\ge1\iff V>0\ \text{ and }\ \sum_{\tau=1}^{t}\sum_{j}\bigl(x^{(\tau)}_{ij}v_{ij}-x^{(\tau)}_{ij}p^{(\tau)}_j\bigr)\ge0 .
--   $$
--
--   So the paper's equivalence holds verbatim except for an autobidder that has received no value: its ratio is $0$ under the convention $0/0=0$, even though its surplus is $0\ge0$. Unlike `ratio_ge_iff`, this statement does not assume a positive payment.
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, proof of Lemma 4.8, p. 33 (PDF p. 36): 'r^{(t'-2)}_i >= 1 <=> sum_{tau=1}^{t'-2} sum_j (x v - x p) >= 0', with the ratio of Definition 4.7 (p. 21).

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical

namespace AutobidInapprox
theorem ratio_ge_one_iff {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (i : N) (t : ℕ)
    (hp : 0 ≤ I.cumPayment m x i t) :
    1 ≤ I.ratio m x i t ↔
      0 < I.cumValue x i t ∧
        0 ≤ ∑ τ ∈ Finset.Icc 1 t, ∑ j, (x τ i j * I.val i j - x τ i j * I.highestOther (m τ) i j) := by
  sorry
end AutobidInapprox
