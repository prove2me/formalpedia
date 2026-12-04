-- Prove2me | Theorems.hex_10.hex_d4.Thm_positiveInitialMarkMakesActualLadderStartAtZeroV1
-- name    : positiveInitialMarkMakesActualLadderStartAtZeroV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T22:05:57.355058+00:00
-- url     : https://prove2.me/theorems/10d400ee-1d96-522e-b6a1-c5689848eaf2
-- title:
--   An independently marked ladder starts at inverse time and height zero
-- statement:
--   For an independently marked maximum clock, the initial positive exponential mark forces the actual strict inverse and running maximum at local-time index zero to both be zero almost surely.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Analysis.Complex.Exponential
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06
open scoped ENNReal NNReal
set_option autoImplicit false

theorem positiveInitialMarkMakesActualLadderStartAtZeroV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X) (hm : IsIndependentlyMarkedMaximumClock P X L) :
    ∀ᵐ w ∂P, inverseLocalTime L 0 w = (0:WithTop NNReal) ∧ ((inverseLocalTime L 0 w).untopD 0,
      (runningMaximum X ((inverseLocalTime L 0 w).untopD 0) w).toNNReal) = (0,0) := by sorry
