-- Prove2me | solution 1 for CVQKD.Gaussian.betaSurvival_eq_one_sub_regularizedBeta
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:46.132989+00:00
-- url     : https://prove2.me/submissions/1bd7e435-5e38-4559-af33-b14f2ca05367

import Definitions.hex_5c.hex_38.Def_CVQKD_Gaussian_BetaBinomial
import Theorems.hex_c1.hex_22.Thm_CVQKD_Gaussian_betaIntegral_pos

noncomputable section

open MeasureTheory Set Polynomial
open scoped BigOperators
open CVQKD
open CVQKD.Gaussian

theorem solution {n : ℕ} (hn : 4 ≤ n)
    (j : ℕ) (η : ℝ) : betaSurvival n j η = 1 - regularizedBeta n j η := by
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_betaDensity n j 0 η) (intervalIntegrable_betaDensity n j η 1)
  change (∫ t in (0 : ℝ)..η, betaDensity n j t) + betaTail n j η = betaIntegral n j at hsum
  unfold betaSurvival regularizedBeta
  have hpos := (betaIntegral_pos hn j).ne'
  apply (div_eq_iff hpos).2
  field_simp
  linarith
