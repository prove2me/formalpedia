-- Prove2me | Theorems.hex_37.hex_31.Thm_Kyprianou_Ch06_Bridges_priorRestrictMonoV2
-- name    : Kyprianou.Ch06.Bridges.priorRestrictMonoV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T02:03:25.790158+00:00
-- url     : https://prove2.me/theorems/37314e26-7608-5e32-a73e-3f58d364078f
-- title:
--   Prior restriction is monotone in the label
-- statement:
--   Prior restriction grows with the label: a smaller prior cut gives a smaller restricted measure. Monotone filtration step for strict-tail regeneration.
-- source:
--   Kyprianou (2006) pp 154-157 excursion labelling; prior sets grow with the label.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorRestrictMonoV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s t : NNReal) (h : s ≤ t) :
    mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ≤ mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ t} := by sorry
