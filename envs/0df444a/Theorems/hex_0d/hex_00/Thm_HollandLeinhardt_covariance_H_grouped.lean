-- Prove2me | Theorems.hex_0d.hex_00.Thm_HollandLeinhardt_covariance_H_grouped
-- name    : HollandLeinhardt.covariance_H_grouped
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:29:07.141832+00:00
-- url     : https://prove2.me/theorems/0d00fa07-9c5f-5230-87a5-8fc48c3401aa
-- title:
--   The covariance of two subgraph counts, grouped by overlap
-- statement:
--   Let $V$ be a finite set of $g$ nodes, $k \in \mathbb{N}$, and let $\mathrm{cls}(\omega, K)$ be the isomorphism class (in any type $\iota$) of the $k$-subgraph on the $k$-subset $K \subseteq V$ of a random digraph at outcome $\omega$, under a probability measure $\mu$, with every event $\{\mathrm{cls}(\cdot, K) = u\}$ measurable. Write $H_u$ for the number of $k$-subgraphs in class $u$ (`H`), $\bar p(u)$ for the average over all $k$-subsets $K$ of $P(\mathrm{cls}(K) = u)$ (`pbar`), and $\bar p_j(u, v)$ (formula 14.16) for the average, over the $\binom gk\binom{g-k}{k-j}\binom kj$ ordered pairs $(K, L)$ of $k$-subsets sharing $j$ nodes, of $P(\mathrm{cls}(K) = u,\ \mathrm{cls}(L) = v)$ (`pbarj`). No independence between arcs is assumed. Then for all classes $u, v$,
--   $$\operatorname{Cov}(H_u, H_v) = \sum_{j=0}^{k}\binom gk\binom{g-k}{k-j}\binom kj\,\bar p_j(u, v) - \binom gk \bar p(u)\cdot\binom gk \bar p(v).$$
--
--   _Role:_ the common form from which the variance and covariance formulas follow.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/HollandLeinhardt/HollandLeinhardt/Theorem.lean#L157-L168

import Mathlib
import Definitions.hex_ff.hex_a3.Def_HL_Theorem

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable {ι : Type*} (k : ℕ) (cls : Ω → Finset V → ι)

theorem HollandLeinhardt.covariance_H_grouped [IsProbabilityMeasure μ]
    (hcls : ∀ K u, MeasurableSet {ω | cls ω K = u}) (u v : ι) :
    cov[H k cls u, H k cls v; μ] =
      ∑ j ∈ range (k + 1), ((Fintype.card V).choose k * (Fintype.card V - k).choose (k - j) *
        k.choose j : ℝ) * pbarj μ k cls j u v -
      ((Fintype.card V).choose k * pbar μ k cls u) *
        ((Fintype.card V).choose k * pbar μ k cls v) := by sorry
