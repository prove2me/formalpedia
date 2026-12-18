-- Prove2me | Theorems.hex_01.hex_74.Thm_ExplainInfoDesign_lemma_C_2
-- name    : ExplainInfoDesign.lemma_C_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:23:47.314261+00:00
-- url     : https://prove2.me/theorems/01745467-5cbc-5af2-8ed5-a280890e5a75
-- title:
--   Lemma C.2 — n ≥ 1 non-overlapping boxes in a box S extend to a decomposition of S into at most (1+4^m)n boxes (corrected: n ≥ 1)
-- statement:
--   **Lemma C.2.** For any non-overlapping axis-aligned rectangles $R_1,\dots,R_n\subseteq S\subseteq\mathbb R^m$, where $S$ is also an axis-aligned rectangle, there exists a decomposition of $S$ into at most $(1+4^m)n$ axis-aligned rectangles, including $R_1,\dots,R_n$.
--
--   Formally: closed boxes $[r_i,R_i]\subseteq[lo,hi]$ ($i=1,\dots,n$, $n\ge1$) with pairwise disjoint interiors; there are $N\le(1+4^m)n$ closed boxes with pairwise disjoint interiors whose union is $[lo,hi]$ and among which every $[r_i,R_i]$ occurs.
--
--   Differences from the source:
--   - correction: any n (including n = 0) → 1 ≤ n; reason: for n = 0 the bound (1 + 4^m)·0 = 0 allows no rectangle, so a nonempty S has no decomposition; the proof's last sentence (the first placement adds fewer regions, "so the bound is (1+4^m)n rather than (1+4^m)n + 1") presupposes a first placement, i.e. n ≥ 1; see DISPROOF.md
--   - reading: axis-aligned rectangles, non-overlapping, decomposition → closed boxes Icc r R (possibly degenerate or empty); pairwise disjoint interiors; a finite family of closed boxes with pairwise disjoint interiors whose union is S; reason: the proof places, removes and slices rectangles up to boundaries, i.e. works with closed rectangles and disjointness of interiors
-- source:
--   Chen, Lin, Tang and Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, Lemma C.2, p. 36 (PDF 37)

import Mathlib
import Definitions.hex_3c.hex_03.Def_ExplainInfoDesign_Environment
open MeasureTheory Set

namespace ExplainInfoDesign

/-- **Lemma C.2** (arXiv:2508.14196v4, p. 36). For any non-overlapping axis-aligned rectangles
`R_1, …, R_n ⊆ S ⊆ ℝ^m`, where `S` is also an axis-aligned rectangle, there exists a
decomposition of `S` into at most `(1 + 4^m) n` axis-aligned rectangles, including
`R_1, …, R_n`.

**Formalization Note.** Rectangles are closed boxes `[r, R] = Icc r R` (possibly degenerate or
empty); "non-overlapping" is pairwise disjoint interiors; a decomposition is a finite family of
closed boxes with pairwise disjoint interiors whose union is `S`. `n ≥ 1` is required: for
`n = 0` a nonempty `S` cannot be decomposed into `0` rectangles. -/
theorem lemma_C_2 (m n : ℕ) (hn : 1 ≤ n) (lo hi : Fin m → ℝ) (r R : Fin n → (Fin m → ℝ))
    (hsub : ∀ i, Icc (r i) (R i) ⊆ Icc lo hi)
    (hdisj : Pairwise fun i j => Disjoint (interior (Icc (r i) (R i))) (interior (Icc (r j) (R j)))) :
    ∃ (N : ℕ) (a b : Fin N → (Fin m → ℝ)), N ≤ (1 + 4 ^ m) * n ∧
      (⋃ k, Icc (a k) (b k)) = Icc lo hi ∧
      (Pairwise fun k l => Disjoint (interior (Icc (a k) (b k))) (interior (Icc (a l) (b l)))) ∧
      ∀ i, ∃ k, Icc (a k) (b k) = Icc (r i) (R i) := by sorry

end ExplainInfoDesign
