-- Prove2me | Theorems.hex_15.hex_90.Thm_Kyprianou_Ch08_StageB_noPointContactBeforeStrictNegativeCrossing
-- name    : Kyprianou.Ch08.StageB.noPointContactBeforeStrictNegativeCrossing
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:20:34.459487+00:00
-- url     : https://prove2.me/theorems/15901cdb-2898-55a2-a040-129336dd22d6
-- title:
--   No exact negative-level visit before strict downcrossing
-- statement:
--   For every fixed strictly negative level, the actual spectrally negative Lévy process cannot visit the level strictly before its first passage below it, almost surely.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_2d.hex_d2.Thm_Kyprianou_Ch08_StageB_exponentialInfimumDepthCDFContinuousPositive
import Theorems.hex_ae.hex_09.Thm_AvramDividend_Classical_levy_running_infimum_joint_time_path_measurable
import Theorems.hex_3b.hex_ff.Thm_AvramDividend_Classical_levy_path_bddBelow_finite_horizon
import Mathlib.Tactic.Linarith

open Filter MeasureTheory ProbabilityTheory Set AvramDividend.Classical
  Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

/-- No exact visit to a fixed strictly negative level occurs before
    strict downcrossing of that level, almost surely. -/

theorem Kyprianou.Ch08.StageB.noPointContactBeforeStrictNegativeCrossing {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    (X : SpectrallyNegativeLevy P F) (D : SpectrallyNegativeModel Ω P)
    (hEq : ∀ᵐ w ∂P, ∀ t, X.X t w = D.X t w)
    (x : ℝ) (hx : 0 < x) :
    ∀ᵐ w ∂P, ∀ t : ℝ≥0, 0 < t → X.X t w = -x →
      tauMinus X.X (-x) w ≤ (t : WithTop ℝ≥0) := by sorry
