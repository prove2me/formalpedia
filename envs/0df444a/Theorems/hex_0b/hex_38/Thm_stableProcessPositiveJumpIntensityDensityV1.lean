-- Prove2me | Theorems.hex_0b.hex_38.Thm_stableProcessPositiveJumpIntensityDensityV1
-- name    : stableProcessPositiveJumpIntensityDensityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T22:05:52.883619+00:00
-- url     : https://prove2.me/theorems/0b3894f2-7d20-51a5-9a26-59a1eb8de454
-- title:
--   Positive jump intensity of an actual strictly stable Lévy process
-- statement:
--   A strictly stable real Lévy process with a nonzero positive jump intensity has Lévy measure on (0,∞) with density a positive constant times z raised to −α−1. Marginal stable scaling gives characteristic-exponent homogeneity; exact Lévy triplet uniqueness gives jump measure homogeneity, and the homogeneous positive tails determine the density.
-- source:
--   Kyprianou (2006), Exercise 7.4(iv): strictly stable positive Lévy density.

import Theorems.hex_50.hex_3f.Thm_stableMarginalScalingGivesExponentHomogeneityV1
import Theorems.hex_8a.hex_83.Thm_homogeneousLevyTripletExponentScalesJumpMeasureV1
import Theorems.hex_d1.hex_bf.Thm_positiveDilationHomogeneityGivesPowerIntensityDensityV1
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

theorem stableProcessPositiveJumpIntensityDensityV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : NNReal → Ω → ℝ) (b : ℝ) (σ2 : NNReal) (Pi : Measure ℝ)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hPi : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b σ2 Pi)
    (α : ℝ) (hα : 0 < α) (hPos : 0 < Pi (Ioi 0))
    (hStable : ∀ t : NNReal, 0 < t → ∀ B : Set ℝ, MeasurableSet B →
      P {w | X t w ∈ B} = P {w | ((t:ℝ)^(1/α)) * X 1 w ∈ B}) :
    ∃ C : ℝ, 0 < C ∧ Pi.restrict (Ioi 0) =
      (volume.restrict (Ioi (0:ℝ))).withDensity (fun z : ℝ =>
        ENNReal.ofReal (C*z^(-α-1))) := by sorry
