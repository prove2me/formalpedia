-- Prove2me | solution 2 for SmoothAmbEq.Gaussian.pi_star_admissible
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:27:33.970983+00:00
-- url     : https://prove2.me/submissions/044759f2-13b7-4870-84f0-1396ebf95b62

import Theorems.hex_00.hex_82.Thm_SmoothAmbEq_Gaussian_pi_star_condition_i
import Theorems.hex_68.hex_9e.Thm_SmoothAmbEq_Gaussian_pi_star_condition_ii

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

open SmoothAmbEq.Gaussian in
theorem solution (M : Model) (a : ℝ) (ha : IsAlphaStar M a)
    (hα : max a (1 - 1 / 2 * (M.σ ^ 2 / (M.σ₀ ^ 2 * M.T))) < M.α) (c : Coeffs)
    (hc : SolvesODE510 M c) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) :
    Admissible M P W (piStar M c) :=
  ⟨pi_star_condition_i M a ha hα c hc P W hW, pi_star_condition_ii M a ha hα c hc P W hW⟩
