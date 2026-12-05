-- Prove2me | Theorems.hex_2d.hex_d2.Thm_Kyprianou_Ch08_StageB_exponentialInfimumDepthCDFContinuousPositive
-- name    : Kyprianou.Ch08.StageB.exponentialInfimumDepthCDFContinuousPositive
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:58:18.566007+00:00
-- url     : https://prove2.me/theorems/2dd2ac04-463e-59e4-8ed7-af4670b9ab73
-- title:
--   Positive-depth continuity of exponential-horizon infimum
-- statement:
--   For the actual spectrally negative Lévy reserve, identified almost surely with a Chapter 8 source model, the distribution function of the depth of the running infimum observed at an independent exponential time is continuous at every positive depth.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_dd.hex_90.Thm_Kyprianou_Ch08_StageB_source_result8_1_v2
import Theorems.hex_80.hex_e7.Thm_Kyprianou_Ch08_StageB_source_result81_avram_down_clock_cdf

open Filter MeasureTheory ProbabilityTheory Set AvramDividend.Classical
  Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

/-- The depth below the starting reserve at an independent exponential
    horizon has a continuous CDF at every positive depth. -/

theorem Kyprianou.Ch08.StageB.exponentialInfimumDepthCDFContinuousPositive {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    (X : SpectrallyNegativeLevy P F) (D : SpectrallyNegativeModel Ω P)
    (hEq : ∀ᵐ w ∂P, ∀ t, X.X t w = D.X t w)
    (q : ℝ) (hq : 0 < q) :
    ContinuousOn (cdf ((P.prod (expMeasure q)).map
      (fun z : Ω × ℝ => -sInf {y : ℝ | ∃ s : ℝ≥0,
        s ≤ z.2.toNNReal ∧ y = X.X s z.1}))) (Ioi (0 : ℝ)) := by sorry
