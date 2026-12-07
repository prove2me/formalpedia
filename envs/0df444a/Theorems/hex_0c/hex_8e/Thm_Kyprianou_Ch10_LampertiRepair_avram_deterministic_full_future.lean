-- Prove2me | Theorems.hex_0c.hex_8e.Thm_Kyprianou_Ch10_LampertiRepair_avram_deterministic_full_future
-- name    : Kyprianou.Ch10.LampertiRepair.avram_deterministic_full_future
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:21:42.764+00:00
-- url     : https://prove2.me/theorems/0c8e771c-43b3-58ff-8241-8b21102fb1f3
-- title:
--   Whole future increments of the Avram source are independent of its observed prefix
-- statement:
--   Apply the actual stopped-history theorem at a deterministic clock and recover arbitrary measurable prefix events from indicators.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.avram_deterministic_full_future {D : Type*} [mD : MeasurableSpace D] (P : Measure D)
    {F : Filtration ℝ≥0 mD} (X : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (a : ℝ≥0) :
    IndepFun (fun w t => X.X (min t a) w)
      (fun w t => X.X (a+t) w - X.X a w) P ∧
    P.map (fun w t => X.X (a+t) w - X.X a w) = P.map (fun w t => X.X t w) := by
  sorry
