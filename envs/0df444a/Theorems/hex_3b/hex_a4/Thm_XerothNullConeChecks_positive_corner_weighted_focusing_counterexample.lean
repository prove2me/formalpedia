-- Prove2me | Theorems.hex_3b.hex_a4.Thm_XerothNullConeChecks_positive_corner_weighted_focusing_counterexample
-- name    : XerothNullConeChecks.positive_corner_weighted_focusing_counterexample
-- status  : Proved
-- author  : @Xeroth
-- created : 2026-11-29T01:18:18.127122+00:00
-- url     : https://prove2.me/theorems/3ba4e6c7-7539-54ca-8e6b-55cdc91569cf
-- title:
--   Positive angular focusing can disappear in a corner-weighted state
-- statement:
--   Two explicit real symmetric idempotents have sum bounded below by two fifths of the identity. Positive diagonal corner factors have constant sum of squares. On the stated vector, their sandwich of the focusing operators 1+tP nevertheless has the baseline eigenvalue for every strength t.
-- source:
--   Original counterexample testing how a local angular estimate would enter the corner-ordered clock. V. Chandrasekaran, arXiv:2611.34924v1, Eqs. (4.24)-(4.27), https://arxiv.org/html/2611.34924v1#S4.E25

import Mathlib

open Matrix
open scoped BigOperators

theorem XerothNullConeChecks.positive_corner_weighted_focusing_counterexample :
    let D₁ : Matrix (Fin 2) (Fin 2) ℝ := !![3, 0; 0, 1]
    let D₂ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 3]
    let P₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1/10, -(3/10); -(3/10), 9/10]
    let P₂ : Matrix (Fin 2) (Fin 2) ℝ := !![9/10, -(3/10); -(3/10), 1/10]
    let ψ : Fin 2 → ℝ := ![1,1]
    P₁ * P₁ = P₁ ∧ P₂ * P₂ = P₂ ∧
    D₁ * D₁ + D₂ * D₂ = (10 : ℝ) • 1 ∧
    (∀ u : Fin 2 → ℝ,
      (2/5 : ℝ) * dotProduct u u ≤ dotProduct u ((P₁ + P₂).mulVec u)) ∧
    (∀ t : ℝ, (D₁ * (1 + t • P₁) * D₁ + D₂ * (1 + t • P₂) * D₂).mulVec ψ
      = (10 : ℝ) • ψ) := by sorry
