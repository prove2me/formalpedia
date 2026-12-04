-- Prove2me | Theorems.hex_34.hex_94.Thm_normalizedRealSourceOriginAndNonzeroSamplesForcePositiveLebesgueLocusV1
-- name    : normalizedRealSourceOriginAndNonzeroSamplesForcePositiveLebesgueLocusV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T21:51:33.062929+00:00
-- url     : https://prove2.me/theorems/349446e0-affd-5362-9630-e3a18b3c38d3
-- title:
--   Positive origin return forces a positive-volume locus on a normalized real Lévy source
-- statement:
--   For the complete actual source and its completed natural filtration, positive strictly positive-time origin return along with small deterministic sample times without origin atoms forces the point-hitting positivity locus to have positive Lebesgue measure. The proof assembles the resolvent comparison, discounted restart, gap, and packing lemmas.
-- source:
--   Bretagnolle (1971), Theorems 1–3, supporting Kyprianou Chapter 7.

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_d8.hex_48.Thm_unitResolventExactDiscountAndEntranceTestsForAnyShrinkingRadiiV1
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem normalizedRealSourceOriginAndNonzeroSamplesForcePositiveLebesgueLocusV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
    (hLev : IsLevyProcess X P) (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (hRC : F.IsRightContinuous)
    (u : ℕ → NNReal) (hu : ∀ n, 0 < u n) (huL : Tendsto u atTop (𝓝 0))
    (hu0 : ∀ n, ∀ᵐ w ∂P, X (u n) w ≠ 0)
    (M : Measure ℝ) [IsProbabilityMeasure M]
    (hM : ∀ B : Set ℝ, MeasurableSet B → M B =
      ∫⁻ t : ℝ, P {w | X t.toNNReal w ∈ B} ∂expMeasure 1)
    (hRet : 0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = 0}) :
    0 < volume {x | 0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = x}} := by sorry
