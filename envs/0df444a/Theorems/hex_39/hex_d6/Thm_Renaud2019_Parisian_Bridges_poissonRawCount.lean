-- Prove2me | Theorems.hex_39.hex_d6.Thm_Renaud2019_Parisian_Bridges_poissonRawCount
-- name    : Renaud2019.Parisian.Bridges.poissonRawCount
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:15:42.938222+00:00
-- url     : https://prove2.me/theorems/39d6ed7c-7dd7-548f-b62e-e47e76366717
-- title:
--   Poisson measure equals the count of active point indices
-- statement:
--   Expand the two sums of Dirac measures and assemble the indicators as a product-index counting measure.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_ed.hex_50.Def_LeanLevy_RandomMeasure_PoissonRandomMeasure
import Mathlib.MeasureTheory.Measure.Count

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

theorem Renaud2019.Parisian.Bridges.poissonRawCount {Ξ E : Type} [MeasurableSpace Ξ] [MeasurableSpace E]
    (K : ℕ → Ξ → ℕ) (X : ℕ → ℕ → Ξ → E) (η : Ξ)
    (B : Set E) (hB : MeasurableSet B) :
    poissonRandomMeasure K X η B =
      (Measure.count : Measure (ℕ × ℕ)) {i | i.2 < K i.1 η ∧ X i.1 i.2 η ∈ B} := by sorry
