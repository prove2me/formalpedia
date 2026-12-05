-- Prove2me | Theorems.hex_01.hex_ad.Thm_Kyprianou_Ch08_StageB_fixedReserveAndFutureIncrementPathProduct
-- name    : Kyprianou.Ch08.StageB.fixedReserveAndFutureIncrementPathProduct
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:04:20.581587+00:00
-- url     : https://prove2.me/theorems/01addd58-a3e3-543c-a316-0ffa98489459
-- title:
--   Fixed reserve and full future increment path have product law
-- statement:
--   At a fixed time, the reserve and the full future-increment path are independent, and the latter has the original full process law.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_61.hex_93.Thm_AvramDividend_Classical_levy_strongMarkov_shiftedPath_indep_stoppedEvent
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory ProbabilityTheory Set AvramDividend.Classical
open scoped NNReal ENNReal Classical
set_option autoImplicit false

/-- The reserve at a fixed time and the entire raw future-increment
    path have product law, with second marginal the original path law. -/

theorem Kyprianou.Ch08.StageB.fixedReserveAndFutureIncrementPathProduct {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} (X : SpectrallyNegativeLevy P F) (s : ℝ≥0) :
    Measure.map (fun w => (X.X s w, fun t : ℝ≥0 => X.X (s + t) w - X.X s w)) P =
      (Measure.map (X.X s) P).prod (Measure.map (fun w t => X.X t w) P) := by sorry
