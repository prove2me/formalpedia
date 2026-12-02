-- Prove2me | Theorems.hex_35.hex_0b.Thm_Kyprianou_Ch06_Bridges_survivalUnionEqV2
-- name    : Kyprianou.Ch06.Bridges.survivalUnionEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T02:15:21.083666+00:00
-- url     : https://prove2.me/theorems/350b3a70-81b8-53e4-9514-3856c6de029e
-- title:
--   Nested survival union collapses to the larger event
-- statement:
--   When s is below t, survival beyond t implies survival beyond s; the union of nested survival events is the larger event. Union step for strict-tail regeneration.
-- source:
--   Kyprianou (2006) pp 154-157 excursion killing; nested survival events union to the larger.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.survivalUnionEqV2
    {Omega : Type} [MeasurableSpace Omega]
    (life : Omega → WithTop NNReal) (s t : NNReal) (h : s ≤ t) :
    {w | (s : WithTop NNReal) < life w} ∪ {w | (t : WithTop NNReal) < life w} = {w | (s : WithTop NNReal) < life w} := by sorry
