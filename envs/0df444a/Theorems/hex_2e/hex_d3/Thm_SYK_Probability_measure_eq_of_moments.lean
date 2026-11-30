-- Prove2me | Theorems.hex_2e.hex_d3.Thm_SYK_Probability_measure_eq_of_moments
-- name    : SYK.Probability.measure_eq_of_moments
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:01:38.322587+00:00
-- url     : https://prove2.me/theorems/2ed36673-9980-5b19-91e5-c3179c56ad6c
-- title:
--   Probability: measure eq of moments
-- statement:
--   Exponentially integrable finite real measures are determined by their
--   polynomial moments.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianMomentDetermination.lean#L56-L87
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianMomentDetermination.lean#L56-L87

module
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.MGFAnalytic
public import Definitions.hex_b3.hex_2f.Def_SYK_Probability_GaussianMomentDetermination
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK SYK.Probability

theorem SYK.Probability.measure_eq_of_moments {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ t : ℝ, Integrable (fun x : ℝ => Real.exp (t * x)) μ)
    (hν : ∀ t : ℝ, Integrable (fun x : ℝ => Real.exp (t * x)) ν)
    (hmom : ∀ n : ℕ, ∫ x : ℝ, x ^ n ∂μ = ∫ x : ℝ, x ^ n ∂ν) :
    μ = ν := by sorry
