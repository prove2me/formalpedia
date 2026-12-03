-- Prove2me | Theorems.hex_11.hex_68.Thm_Kyprianou_Ch06_Bridges_canonicalStateFromTripleMeasurableV3
-- name    : Kyprianou.Ch06.Bridges.canonicalStateFromTripleMeasurableV3
-- status  : Disproved
-- author  : @WillR
-- created : 2026-12-02T18:32:28.825728+00:00
-- url     : https://prove2.me/theorems/1168777a-e036-5719-bee8-681f933ba3c3
-- title:
--   Kyprianou.Ch06.Bridges.canonicalStateFromTripleMeasurableV3
-- statement:
--   Automatically extracted helper theorem Kyprianou.Ch06.Bridges.canonicalStateFromTripleMeasurableV3 from oversized parent candidate 62bc95d2128256129b99e5e155416a8c85c55129c67afbc0e6bebb3b54b2b5d2.
-- source:
--   candidate-decomposition:53637ae3-33ea-5f68-b245-d4e17f9b8749:62bc95d2128256129b99e5e155416a8c85c55129c67afbc0e6bebb3b54b2b5d2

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

namespace Kyprianou.Ch06.Bridges
theorem canonicalStateFromTripleMeasurableV3 :
    Measurable canonicalStateFromTripleV3 := by sorry
end Kyprianou.Ch06.Bridges
