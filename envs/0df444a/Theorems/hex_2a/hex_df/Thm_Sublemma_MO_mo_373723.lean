-- Prove2me | Theorems.hex_2a.hex_df.Thm_Sublemma_MO_mo_373723
-- name    : Sublemma.MO.mo_373723
-- status  : Disproved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:29.777196+00:00
-- url     : https://prove2.me/theorems/2adfc21c-83c3-5959-ab92-a098aab9dd31
-- title:
--   Can we show equivalence of two distributions based on their statistics?
-- statement:
--   # Can we show equivalence of two distributions based on their statistics?
--
--   Source: https://mathoverflow.net/questions/373723
--   Credit: @faddat
--
--   The question: Let `p, q` be two distributions on `ℝ^d`. Let `f : ℝ^d × ℝ^d → ℝ`. Under what
--   conditions does `E_{x∼p} f(x,z) = E_{x∼q} f(x,z)` for all `z ∈ ℝ^d` indicate `p = q` a.e.?
--   For example, can we prove `p = q` a.e. when `f(x,z) = tanh(xᵀ z)`?
--
--   We state the concrete claim of the last sentence: for `f(x,z) = tanh(xᵀ z)`, equality of the
--   expectations for all `z` implies `p = q`.
--
--   Interpretation choices.
--   * `ℝ^d` is `EuclideanSpace ℝ (Fin d)` and `xᵀ z` is the inner product `inner ℝ x z`.
--   * The phrase `p = q a.e.` indicates that the distributions are given by probability densities with
--     respect to Lebesgue measure.  So `p` and `q` are probability measures that are absolutely
--     continuous with respect to the Lebesgue measure `volume`; for such measures equality `p = q` is
--     the same as almost everywhere equality of the densities.
--   * `E_{x∼p} f(x,z)` is the Bochner integral of the bounded continuous function `x ↦ tanh(xᵀ z)`
--     with respect to `p`.
-- source:
--   https://mathoverflow.net/questions/373723

import Mathlib

set_option autoImplicit false

open MeasureTheory

namespace Sublemma.MO
theorem mo_373723 : ∀ (d : ℕ) (p q : Measure (EuclideanSpace ℝ (Fin d))),
    IsProbabilityMeasure p → IsProbabilityMeasure q → p ≪ volume → q ≪ volume →
    (∀ z : EuclideanSpace ℝ (Fin d),
      ∫ x, Real.tanh (inner ℝ x z) ∂p = ∫ x, Real.tanh (inner ℝ x z) ∂q) →
    p = q := by sorry
end Sublemma.MO
