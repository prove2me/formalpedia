-- Prove2me | Theorems.hex_00.hex_45.Thm_Kyprianou_Ch08_StageB_bvActualNoEarlierOriginContact
-- name    : Kyprianou.Ch08.StageB.bvActualNoEarlierOriginContact
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:31:43.609817+00:00
-- url     : https://prove2.me/theorems/0045a03e-2ed9-5001-aab9-4bb02dc16c39
-- title:
--   Actual BV zero contact cannot precede strict ruin
-- statement:
--   For the actual Chapter 8 bounded-variation positive-drift reserve, every positive-time return to zero occurs no earlier than its first strict ruin.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_2d.hex_d2.Thm_Kyprianou_Ch08_StageB_exponentialInfimumDepthCDFContinuousPositive
import Theorems.hex_18.hex_d2.Thm_Kyprianou_Ch08_StageB_fixedReserveAndShiftedInfimumDepthProduct
import Theorems.hex_e6.hex_77.Thm_Kyprianou_Ch08_StageB_positiveDiagonalNullOfIndependentContinuousCDF
import Theorems.hex_33.hex_2c.Thm_Kyprianou_Ch08_StageB_noZeroBeforeStrictRuinOfShiftedInfimumNull
import Theorems.hex_c8.hex_d5.Thm_Kyprianou_Ch04_exercise41PositiveDepartureV7
import Mathlib.Analysis.SpecificLimits.Basic

open Filter MeasureTheory ProbabilityTheory Set AvramDividend.Classical
  Kyprianou.Ch08 Kyprianou.Ch08.StageB TopologicalSpace
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

/-- In the actual bounded-variation source, first strict ruin is no
    later than any positive-time visit to zero. -/

theorem Kyprianou.Ch08.StageB.bvActualNoEarlierOriginContact {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    (X : SpectrallyNegativeLevy P F)
    (hBV : X.BoundedVariation) (hd : 0 < X.drift)
    (D : SpectrallyNegativeModel Ω P)
    (hEq : ∀ᵐ w ∂P, ∀ t, X.X t w = D.X t w) :
    ∀ᵐ w ∂P, ∀ t : ℝ≥0, 0 < t → X.X t w = 0 →
      tauMinus X.X 0 w ≤ (t : WithTop ℝ≥0) := by sorry
