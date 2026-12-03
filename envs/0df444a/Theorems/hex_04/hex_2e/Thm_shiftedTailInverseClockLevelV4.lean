-- Prove2me | Theorems.hex_04.hex_2e.Thm_shiftedTailInverseClockLevelV4
-- name    : shiftedTailInverseClockLevelV4
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T21:12:21.252879+00:00
-- url     : https://prove2.me/theorems/042e9321-2799-552d-8725-4e1bbd09eb4c
-- title:
--   shiftedTailInverseClockLevelV4
-- statement:
--   Automatically extracted helper theorem shiftedTailInverseClockLevelV4 from oversized parent candidate 8b30b1691e518e9d79c8f74219196532cc1a942a3597b60d8ef4634128528077.
-- source:
--   candidate-decomposition:b01997c1-c871-5a43-9df1-b3553cc194bc:8b30b1691e518e9d79c8f74219196532cc1a942a3597b60d8ef4634128528077

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.Analysis.SpecificLimits.Basic
import Definitions.hex_45.hex_d0.Def_Kyprianou_Ch06_Bridges_canonicalStateFromTripleV3
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

theorem shiftedTailInverseClockLevelV4
    {Omega : Type} [MeasurableSpace Omega]
    (L : NNReal → Omega → NNReal) (s : NNReal) (w : Omega)
    (hContinuous : Continuous (fun t : NNReal => L t w))
    (hMonotone : Monotone (fun t : NNReal => L t w))
    (hZero : L 0 w = 0)
    (hFinite : excursionInverseClockV2 L s w ≠ ⊤) :
    (s : WithTop NNReal) < totalLocalTimeV2 L w ∧
      L ((excursionInverseClockV2 L s w).untopD 0) w = s ∧
      (∀ t : NNReal, t < (excursionInverseClockV2 L s w).untopD 0 →
        L t w ≤ s) := by sorry
