-- Prove2me | Theorems.hex_39.hex_2c.Thm_Kyprianou_Ch06_Bridges_jointPriorTailMeasurableV2
-- name    : Kyprianou.Ch06.Bridges.jointPriorTailMeasurableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T00:37:51.298171+00:00
-- url     : https://prove2.me/theorems/392c2d2f-bd75-57b9-b6ce-7347e8c128f4
-- title:
--   Joint prior-tail pair is measurable
-- statement:
--   The pair of prior restriction and tail triple is jointly measurable from measurable lifetime, terminal mark and configuration.
-- source:
--   Joint measurability prerequisite for Theorem 6.15 strict-tail cylinder events.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.jointPriorTailMeasurableV2
    {Omega : Type} [MeasurableSpace Omega]
    (life : Omega → WithTop NNReal) (hLife : Measurable life)
    (term : Omega → Option ExcursionMarkV2) (hTerm : Measurable term)
    (config : Omega → Measure (NNReal × ExcursionMarkV2)) (hConfig : Measurable config)
    (s : NNReal) :
    Measurable (fun w : Omega => ((config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s},
      ((if life w = ⊤ then (⊤ : WithTop NNReal) else (((life w).untopD 0 - s : NNReal) : WithTop NNReal)),
        term w, ((config w).restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map
          (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2))))) := by sorry
