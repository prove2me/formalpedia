-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.priorTailJointMeasurableSurvivalV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T17:52:10.217165+00:00
-- url     : https://prove2.me/submissions/1142f736-acb4-468f-aa11-926486f09c0d

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_29.hex_0d.Thm_Kyprianou_Ch06_Bridges_priorRestrictMapMeasurableV2
import Theorems.hex_e9.hex_d7.Thm_Kyprianou_Ch06_Bridges_tailShiftedRestrictMapMeasurableV2
import Theorems.hex_9d.hex_84.Thm_Kyprianou_Ch06_Bridges_survivalEventMeasurableV2
import Theorems.hex_be.hex_b2.Thm_Kyprianou_Ch06_WorkerC_stoppedInformationCharacterisation
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (life : Omega → WithTop NNReal) (hLife : Measurable life)
    (config : Omega → Measure (NNReal × Kyprianou.Ch06.ExcursionMarkV2)) (hConfig : Measurable config)
    (s : NNReal) :
    MeasurableSet {w : Omega | (s : WithTop NNReal) < life w} ∧
    Measurable (fun w : Omega => (config w).restrict {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | a.1 ≤ s}) ∧
    Measurable (fun w : Omega => ((config w).restrict {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | s < a.1}).map (fun a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 => (a.1 - s, a.2))) ∧
    Measurable (fun w : Omega => ((config w).restrict {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | a.1 ≤ s},
      ((config w).restrict {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | s < a.1}).map (fun a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 => (a.1 - s, a.2)))) := by
  have hSurv : MeasurableSet {w : Omega | (s : WithTop NNReal) < life w} :=
    Kyprianou.Ch06.Bridges.survivalEventMeasurableV2 life hLife s
  have hPriorMap : Measurable (fun mu : Measure (NNReal × Kyprianou.Ch06.ExcursionMarkV2) =>
      mu.restrict {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | a.1 ≤ s}) :=
    Kyprianou.Ch06.Bridges.priorRestrictMapMeasurableV2 s
  have hPrior : Measurable (fun w : Omega =>
      (config w).restrict {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | a.1 ≤ s}) :=
    hPriorMap.comp hConfig
  have hTailMap : Measurable (fun mu : Measure (NNReal × Kyprianou.Ch06.ExcursionMarkV2) =>
      (mu.restrict {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | s < a.1}).map
        (fun a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 => (a.1 - s, a.2))) :=
    Kyprianou.Ch06.Bridges.tailShiftedRestrictMapMeasurableV2 s
  have hTail : Measurable (fun w : Omega =>
      ((config w).restrict {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | s < a.1}).map
        (fun a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 => (a.1 - s, a.2))) :=
    hTailMap.comp hConfig
  have hJoint : Measurable (fun w : Omega =>
      ((config w).restrict {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | a.1 ≤ s},
        ((config w).restrict {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | s < a.1}).map
          (fun a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 => (a.1 - s, a.2)))) :=
    hPrior.prodMk hTail
  have hSurv' : MeasurableSet {w : Omega | (s : WithTop NNReal) < life w} := hSurv
  have hPrior' : Measurable (fun w : Omega =>
      (config w).restrict {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | a.1 ≤ s}) := hPrior
  have hTail' : Measurable (fun w : Omega =>
      ((config w).restrict {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | s < a.1}).map
        (fun a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 => (a.1 - s, a.2))) := hTail
  have hJoint' : Measurable (fun w : Omega =>
      ((config w).restrict {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | a.1 ≤ s},
        ((config w).restrict {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | s < a.1}).map
          (fun a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 => (a.1 - s, a.2)))) := hJoint
  exact ⟨hSurv', hPrior', hTail', hJoint'⟩
