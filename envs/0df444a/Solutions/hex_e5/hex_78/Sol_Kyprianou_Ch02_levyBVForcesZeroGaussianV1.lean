-- Prove2me | solution 1 for Kyprianou.Ch02.levyBVForcesZeroGaussianV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-23T22:47:50.7659+00:00
-- url     : https://prove2.me/submissions/05e15595-fe60-47a1-bc47-31e54c4f9560

import Mathlib
import Theorems.hex_5f.hex_a8.Thm_Kyprianou_Ch02_levyBVExponentialGridPowerLowerBoundV1
import Theorems.hex_7d.hex_09.Thm_Kyprianou_Ch02_levyGaussianZeroOfExponentialGridPowerLowerBoundV1
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
open MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Reduce the BV Gaussian necessity to positive exponential variation transforms. -/
theorem solution
    (a : ℝ) (σ : ℝ≥0) (levyMeasure : Measure ℝ)
    (hlevyMeasure : ProbabilityTheory.IsLevyMeasure levyMeasure)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ)
    (hX : ProbabilityTheory.IsLevyProcess X P)
    (hchar : ∀ (t : ℝ≥0) (ξ : ℝ),
      charFun (P.map (X t)) ξ =
        Complex.exp ((((t : ℝ) : ℂ)) *
          Kyprianou.Ch01.levyTripleExponent
            ⟨-a, σ ^ 2, levyMeasure, hlevyMeasure⟩ ξ)) :
    (∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t : ℝ≥0 => X t ω) Set.univ) →
    σ = 0 := by
  intro hBV
  exact Kyprianou.Ch02.levyGaussianZeroOfExponentialGridPowerLowerBoundV1
    a σ levyMeasure hlevyMeasure P X hX hchar
    (Kyprianou.Ch02.levyBVExponentialGridPowerLowerBoundV1 P X hX hBV)
