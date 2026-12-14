-- Prove2me | solution 1 for OTSensitivity.MaxFun.eq_57
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:42:20.744193+00:00
-- url     : https://prove2.me/submissions/f68ea5f0-f080-44ca-bdf4-d9c491587aa6

import Mathlib
import Definitions.hex_75.hex_a7.Def_RWPI_SqrtLasso_transportCost
import Definitions.hex_99.hex_d2.Def_OTSensitivity_MaxFun_Setting

open MeasureTheory ProbabilityTheory OTSensitivity.MaxFun
open scoped ENNReal

theorem solution {𝒴 : Type*} [TopologicalSpace 𝒴] [PolishSpace 𝒴] [MeasurableSpace 𝒴] [BorelSpace 𝒴]
    (k : 𝒴 → 𝒴 → ℝ≥0∞) (hk : IsCost k)
    (ν ν' : Measure 𝒴) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] :
    RWPI.SqrtLasso.transportCost k ν ν' ≤ ∫⁻ y, ∫⁻ y', k y y' ∂ν' ∂ν := by
  unfold RWPI.SqrtLasso.transportCost
  refine iInf₂_le_of_le (ν.prod ν') ⟨inferInstance, by simp, by simp⟩ ?_
  exact (lintegral_prod (Function.uncurry k) hk.1.measurable.aemeasurable).le
