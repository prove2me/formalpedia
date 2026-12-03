-- Prove2me | Theorems.hex_46.hex_be.Thm_canonicalExcursionTraceTestMeasurableV7
-- name    : canonicalExcursionTraceTestMeasurableV7
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T22:26:08.73666+00:00
-- url     : https://prove2.me/theorems/46be8ec7-9751-5e3d-b69a-def172e36194
-- title:
--   canonicalExcursionTraceTestMeasurableV7
-- statement:
--   Automatically extracted helper theorem canonicalExcursionTraceTestMeasurableV7 from oversized parent candidate cebf4a9e9a4abac5efbb5f15eef432dc3133c44653a17defa6842eccefbf82af.
-- source:
--   candidate-decomposition:9cdbf706-ccf0-5674-87a0-2e414bc53327:cebf4a9e9a4abac5efbb5f15eef432dc3133c44653a17defa6842eccefbf82af

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_45.hex_d0.Def_Kyprianou_Ch06_Bridges_canonicalStateFromTripleV3
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set Kyprianou.Ch06.Bridges
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

theorem canonicalExcursionTraceTestMeasurableV7 :
    let G : Set (NNReal → ℝ × ℝ × NNReal) := {g |
      (g 0).1 = 0 ∧
      (∀ t, ContinuousWithinAt (fun u => (g u).1) (Ici t) t) ∧
      (∀ t, BddAbove ((fun u => (g u).1) '' Icc 0 t)) ∧
      Monotone (fun t => (g t).2.2) ∧
      (∀ s z, indexedExcursionDataV2 (fun t (_ : Unit) => (g t).1)
        (fun t (_ : Unit) => (g t).2.2) s () = some z → ValidExcursionMarkV2 z)}
    ∀ (B : Set (WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2))),
      MeasurableSet B → ∃ C : Set (NNReal → ℝ × ℝ × NNReal), MeasurableSet C ∧
      ∀ g ∈ G, canonicalStateFromTripleV3 g ∈ B ↔ g ∈ C := by sorry
