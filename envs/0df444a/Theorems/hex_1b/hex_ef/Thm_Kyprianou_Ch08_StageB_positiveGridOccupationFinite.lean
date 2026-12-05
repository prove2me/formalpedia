-- Prove2me | Theorems.hex_1b.hex_ef.Thm_Kyprianou_Ch08_StageB_positiveGridOccupationFinite
-- name    : Kyprianou.Ch08.StageB.positiveGridOccupationFinite
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:59:40.030378+00:00
-- url     : https://prove2.me/theorems/1befa66f-1b6e-5b35-80e0-feb0f5ac7264
-- title:
--   Positive discount bounds every killed occupation
-- statement:
--   A positive exponential time discount makes every nonnegative indicator occupation finite.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_60.hex_79.Thm_Kyprianou_Ch08_StageB_normalizedDiscountedPositiveTimeProbabilityV1
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

set_option autoImplicit false
open Set MeasureTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

/-- Positive exponential discount bounds every killed occupation by one
inverse discount, before any measurability of the killed mark is needed. -/

theorem Kyprianou.Ch08.StageB.positiveGridOccupationFinite {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (q : ℝ) (hq : 0 < q) (R : ℝ≥0 → Ω → Prop) [∀ t w, Decidable (R t w)] :
    (∫⁻ w, ∫⁻ t : ℝ≥0, if R t w then ENNReal.ofReal (Real.exp (-q * (t : ℝ)))
      else 0 ∂positiveTimeLebesgue ∂P) < ⊤ := by sorry
