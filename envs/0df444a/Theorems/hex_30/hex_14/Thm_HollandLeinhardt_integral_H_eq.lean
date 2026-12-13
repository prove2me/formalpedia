-- Prove2me | Theorems.hex_30.hex_14.Thm_HollandLeinhardt_integral_H_eq
-- name    : HollandLeinhardt.integral_H_eq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:28:27.962052+00:00
-- url     : https://prove2.me/theorems/301436f8-5656-58c8-a794-087fa3d5766d
-- title:
--   The mean of a subgraph count (14.15)
-- statement:
--   Let $V$ be a finite set of $g$ nodes, $k \in \mathbb{N}$, and let $\mathrm{cls}(\omega, K)$ be the isomorphism class (in any type $\iota$) of the $k$-subgraph on the $k$-subset $K \subseteq V$ of a random digraph at outcome $\omega$, under a probability measure $\mu$, with every event $\{\mathrm{cls}(\cdot, K) = u\}$ measurable. Write $H_u$ for the number of $k$-subgraphs in class $u$ (`H`), $\bar p(u)$ for the average over all $k$-subsets $K$ of $P(\mathrm{cls}(K) = u)$ (`pbar`), and $\bar p_j(u, v)$ (formula 14.16) for the average, over the $\binom gk\binom{g-k}{k-j}\binom kj$ ordered pairs $(K, L)$ of $k$-subsets sharing $j$ nodes, of $P(\mathrm{cls}(K) = u,\ \mathrm{cls}(L) = v)$ (`pbarj`). No independence between arcs is assumed. Then
--   $$\mathbb E(H_u) = \binom gk \bar p(u).$$
--
--   _Role:_ formula (14.15) of Holland and Leinhardt (1975); Wasserman and Faust, *Social Network Analysis* (1994), §14.3.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/HollandLeinhardt/HollandLeinhardt/Theorem.lean#L131-L134

import Mathlib
import Definitions.hex_ff.hex_a3.Def_HL_Theorem

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable {ι : Type*} (k : ℕ) (cls : Ω → Finset V → ι)

theorem HollandLeinhardt.integral_H_eq [IsProbabilityMeasure μ] (hcls : ∀ K u, MeasurableSet {ω | cls ω K = u})
    (u : ι) : μ[H k cls u] = (Fintype.card V).choose k * pbar μ k cls u := by sorry
