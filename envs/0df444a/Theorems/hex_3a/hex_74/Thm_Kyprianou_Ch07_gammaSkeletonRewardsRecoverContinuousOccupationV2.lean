-- Prove2me | Theorems.hex_3a.hex_74.Thm_Kyprianou_Ch07_gammaSkeletonRewardsRecoverContinuousOccupationV2
-- name    : Kyprianou.Ch07.gammaSkeletonRewardsRecoverContinuousOccupationV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T16:00:31.250438+00:00
-- url     : https://prove2.me/theorems/3a7453de-62d2-5404-b849-9f81c7bc7a60
-- title:
--   Gamma skeleton rewards sum to continuous potential
-- statement:
--   At unit sampling rate the sum of the gamma arrival densities is one on the nonnegative time axis. Integrating a nonnegative measurable reward against every arrival density and adding reproduces the nonnegative-time Lebesgue integral by Tonelli.
-- source:
--   Kyprianou (2006), Theorem 7.5, printed p. 184: supporting Lean lemma.

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Theorems.hex_a4.hex_05.Thm_Kyprianou_Ch01_gammaArrivalPointwiseENNRealSum
import Theorems.hex_58.hex_cc.Thm_Kyprianou_Ch01_gammaArrivalDensityMeasurablePublic
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch07.gammaSkeletonRewardsRecoverContinuousOccupationV2
    (g : ℝ → ENNReal) (hg : Measurable g) :
    (∑' n : ℕ, ∫⁻ t in Ici (0 : ℝ), LevyFoundations.arrivalGammaDensity 1 n t * g t) =
      ∫⁻ t in Ici (0 : ℝ), g t := by
  sorry
