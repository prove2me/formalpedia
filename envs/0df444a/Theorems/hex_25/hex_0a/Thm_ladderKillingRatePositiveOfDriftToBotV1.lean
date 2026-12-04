-- Prove2me | Theorems.hex_25.hex_0a.Thm_ladderKillingRatePositiveOfDriftToBotV1
-- name    : ladderKillingRatePositiveOfDriftToBotV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:43:10.810654+00:00
-- url     : https://prove2.me/theorems/250addc2-7986-5190-9d08-d7f07d750d37
-- title:
--   Drift to minus infinity forces positive actual ladder killing rate
-- statement:
--   For an admissible ascending local time of a real Lévy process drifting to minus infinity, the killing rate read from the inverse-clock survival transform is strictly positive. The clock has bounded total level pathwise because its contact support is eventually empty.
-- source:
--   Kyprianou Chapter 7 Theorem 7.6

import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Stieltjes
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem ladderKillingRatePositiveOfDriftToBotV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Ω)
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hd : ∀ᵐ w ∂P, Tendsto (fun t : NNReal => X t w) atTop atBot)
    (q : ℝ)
    (hSurv : ∀ r : NNReal,
      (∫ w, if inverseLocalTime L r w = ⊤ then (0 : ℝ) else 1 ∂P) =
        Real.exp (-(r : ℝ) * q)) :
    0 < q := by sorry
