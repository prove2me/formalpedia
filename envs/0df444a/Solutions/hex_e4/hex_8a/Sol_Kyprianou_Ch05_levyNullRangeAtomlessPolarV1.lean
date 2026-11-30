-- Prove2me | solution 1 for Kyprianou.Ch05.levyNullRangeAtomlessPolarV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T00:31:34.927538+00:00
-- url     : https://prove2.me/submissions/13105fa8-7aa6-4223-a72c-cdb3685a8c8f

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Theorems.hex_36.hex_70.Thm_Kyprianou_Ch05_levyNullRangeAtomlessZeroPolarV1
import Theorems.hex_92.hex_ef.Thm_Kyprianou_Ch05_levyZeroPolarToAllViaPoissonV1
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Reduce all-point polarity to zero polarity and Poisson perturbation. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ)
    (hX : IsLevyProcess X P)
    (hAtom : ∀ t : ℝ≥0, 0 < t → ∀ x : ℝ, P {ω | X t ω = x} = 0)
    (hRange : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      volume (closure ((fun t => X t ω) '' Icc 0 T)) = 0) :
    ∀ x : ℝ, P {ω | ∃ t : ℝ≥0, 0 < t ∧ X t ω = x} = 0 := by
  refine Kyprianou.Ch05.levyZeroPolarToAllViaPoissonV1 ?_ P X hX hAtom hRange
  intro Ω' m Q hQ Y hY ha hr
  exact @Kyprianou.Ch05.levyNullRangeAtomlessZeroPolarV1 Ω' m Q hQ Y hY ha hr

