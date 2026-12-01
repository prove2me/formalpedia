-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailShiftedRestrictMapMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T00:14:42.077996+00:00
-- url     : https://prove2.me/submissions/c4f1d4d2-9c56-4c27-8345-10f9c624ab52

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_38.hex_44.Thm_Kyprianou_Ch06_Bridges_tailShiftMapMeasurableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem solution
    (s : NNReal) :
    Measurable (fun mu : Measure (NNReal × ExcursionMarkV2) => (mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2))) := by
  have hS : MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1} :=
    measurable_fst measurableSet_Ioi
  have hShift : Measurable (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) :=
    Kyprianou.Ch06.Bridges.tailShiftMapMeasurableV2 s
  have hRestrict : Measurable (fun mu : Measure (NNReal × ExcursionMarkV2) => mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}) := by
    apply Measure.measurable_of_measurable_coe
    intro T hT
    have hEq : (fun mu : Measure (NNReal × ExcursionMarkV2) => (mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}) T)
        = (fun mu : Measure (NNReal × ExcursionMarkV2) => mu (T ∩ {a : NNReal × ExcursionMarkV2 | s < a.1})) := by
      funext mu
      exact Measure.restrict_apply hT
    rw [hEq]
    exact Measure.measurable_coe (hT.inter hS)
  exact (Measure.measurable_map _ hShift).comp hRestrict
