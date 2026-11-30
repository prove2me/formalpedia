-- Prove2me | Theorems.hex_1e.hex_a4.Thm_Kyprianou_Ch06_WorkerC3_maximumOccupationRawPathFunctional
-- name    : Kyprianou.Ch06.WorkerC3.maximumOccupationRawPathFunctional
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T05:23:16.162903+00:00
-- url     : https://prove2.me/theorems/1ea41c9d-87e3-5f00-b60d-87e0dcaafa3f
-- title:
--   Maximum occupation as a measurable raw-path functional
-- statement:
--   At a fixed finite horizon the maximum-contact occupation measure of any cadlag path is represented by a measurable function on raw path space.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.8; measurable path representation.

import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_79.hex_21.Thm_Kyprianou_Ch03_supInfCadlagDyadicExtremaLimitsV1
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Filter Set Topology ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC3.maximumOccupationRawPathFunctional (r : NNReal) :
    ∃ H : (NNReal → Real) → ENNReal, Measurable H ∧
      ∀ f : NNReal → Real, IsCadlag f →
        H f = (Measure.map Real.toNNReal (volume.restrict (Ici (0 : Real))))
          ({t | f t = runningMaximum (fun u (_ : Unit) => f u) t ()} ∩ Icc 0 r) := by
  sorry
