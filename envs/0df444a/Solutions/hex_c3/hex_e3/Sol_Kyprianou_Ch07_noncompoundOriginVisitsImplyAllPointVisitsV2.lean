-- Prove2me | solution 1 for Kyprianou.Ch07.noncompoundOriginVisitsImplyAllPointVisitsV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:39:57.468318+00:00
-- url     : https://prove2.me/submissions/4d716a5a-de4e-4dbc-b7b4-ba1dfae0f31f

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Theorems.hex_91.hex_81.Thm_Kyprianou_Ch07_noncompoundOriginRecurrenceHasDenseMarginalAccessibilityV2
import Theorems.hex_83.hex_13.Thm_Kyprianou_Ch07_originReturnsAndMarginalAccessibilityImplyAllPointVisitsV2
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → Real) (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNC : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (h0 : ∀ᵐ w ∂P, ∀ a : Real, 0 < a →
        ∀ T : NNReal, ∃ t ≥ T, |X t w| < a) :
    ∀ x : Real, ∀ᵐ w ∂P, ∀ epsilon : Real, 0 < epsilon →
        ∀ T : NNReal, ∃ t ≥ T, |X t w - x| < epsilon := by
  exact Kyprianou.Ch07.originReturnsAndMarginalAccessibilityImplyAllPointVisitsV2 P X hX h0
    (Kyprianou.Ch07.noncompoundOriginRecurrenceHasDenseMarginalAccessibilityV2 P X hX hNC h0)
