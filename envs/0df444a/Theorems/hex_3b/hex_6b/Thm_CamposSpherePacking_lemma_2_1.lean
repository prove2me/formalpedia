-- Prove2me | Theorems.hex_3b.hex_6b.Thm_CamposSpherePacking_lemma_2_1
-- name    : CamposSpherePacking.lemma_2_1
-- status  : Open
-- author  : @LG
-- created : 2026-12-05T11:57:04.189075+00:00
-- url     : https://prove2.me/theorems/3b6ba76c-d7d8-54c5-9dc3-ca6bf95d6953
-- title:
--   Lemma 2.1: finite discretization with controlled degrees
-- statement:
--   For every $d\ge1000$ and every bounded measurable region $\Omega\subseteq\mathbb{R}^d$, there are a radius $r$ whose ball about the origin has volume one and a finite set $X\subseteq\Omega$ with $|X|\ge(1-1/d)(d/(4\log d))^{d/2}2^{-d}\operatorname{Vol}(\Omega)$. In the graph on $X$ joining distinct points at distance at most $2r$, every vertex has degree at most $\Delta(1+\Delta^{-1/3})$ and every distinct pair has at most $\Delta\exp(-(\log d)^2/8)$ common neighbors, where $\Delta=(d/(4\log d))^{d/2}$. The Lean statement represents the finite set cardinality and region volume in real arithmetic.
-- source:
--   Campos, Jenssen, Michelen, and Sahasrabudhe, “A new lower bound for sphere packing,” arXiv:2312.10026, Lemma 2.1, https://arxiv.org/abs/2312.10026

import Definitions.hex_6f.hex_5b.Def_CamposSpherePacking_candidateConflictNeighbors
import Definitions.hex_3a.hex_b6.Def_CamposSpherePacking_discretizationDegreeScale
open scoped ENNReal

namespace CamposSpherePacking
theorem lemma_2_1 (d : ℕ) (hd : 1000 ≤ d)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩbounded : Bornology.IsBounded Ω) (hΩmeasurable : MeasurableSet Ω) :
    ∃ r : ℝ,
      MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) =
        (1 : ℝ≥0∞) ∧
      ∃ X : Finset (EuclideanSpace ℝ (Fin d)),
        (∀ x ∈ X, x ∈ Ω) ∧
        (1 - 1 / (d : ℝ)) * discretizationDegreeScale d /
            (2 : ℝ) ^ d * (MeasureTheory.volume Ω).toReal ≤
          (X.card : ℝ) ∧
        (∀ x ∈ X,
          ((candidateConflictNeighbors X r x).card : ℝ) ≤
            discretizationDegreeScale d *
              (1 + Real.rpow (discretizationDegreeScale d) (-1 / 3 : ℝ))) ∧
        (∀ x ∈ X, ∀ y ∈ X, x ≠ y →
          ((candidateConflictNeighbors X r x ∩
            candidateConflictNeighbors X r y).card : ℝ) ≤
              discretizationDegreeScale d *
                Real.exp (- (Real.log (d : ℝ)) ^ 2 / 8)) := by
  sorry
end CamposSpherePacking
