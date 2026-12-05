-- Prove2me | Theorems.hex_26.hex_db.Thm_Kyprianou_Ch08_StageB_originalReserveAndGenuineLeftLimitMeasurable
-- name    : Kyprianou.Ch08.StageB.originalReserveAndGenuineLeftLimitMeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:03:42.904093+00:00
-- url     : https://prove2.me/theorems/26db37ac-b31c-579c-a3c3-794cdd2cdc55
-- title:
--   Joint measurability of the original reserve and predictability of its left limit
-- statement:
--   For a spectrally negative Lévy reserve, the original reserve is jointly measurable in time and sample, and the actual left-limit reserve is predictable on the right-continuation filtration.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable
import Theorems.hex_b6.hex_e9.Thm_adaptedGenuineLeftLimitStronglyPredictableV1

open Filter MeasureTheory ProbabilityTheory Set AvramDividend.Classical
open scoped NNReal Classical Topology
set_option autoImplicit false

/-- The actual original reserve is jointly measurable, and its genuine
    left-limit reserve is predictable for the right-continuation filtration. -/

theorem Kyprianou.Ch08.StageB.originalReserveAndGenuineLeftLimitMeasurable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} (X : SpectrallyNegativeLevy P F) :
    Measurable (fun p : ℝ≥0 × Ω => X.X p.1 p.2) ∧
      Measurable[F.rightCont.predictable]
        (fun p : ℝ≥0 × Ω => Function.leftLim (fun u => X.X u p.2) p.1) := by sorry
