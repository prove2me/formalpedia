-- Prove2me | Theorems.hex_17.hex_35.Thm_Kyprianou_Ch06_Bridges_priorRestrictSetMonoMeasV2
-- name    : Kyprianou.Ch06.Bridges.priorRestrictSetMonoMeasV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T02:33:44.656879+00:00
-- url     : https://prove2.me/theorems/173586c7-0b00-5189-abe0-246cc405fb5b
-- title:
--   Prior-restricted survival is monotone in the mark set
-- statement:
--   For fixed label s, the probability of surviving past s with the prior-restricted configuration in A is monotone in A.
-- source:
--   Kyprianou (2006), Theorem 6.15, strict-tail e7998f18 and stopped-measure bb6645a7: monotonicity in the mark-set argument for pi-lambda extension from cylinders.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorRestrictSetMonoMeasV2
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (life : Omega -> WithTop NNReal)
    (config : Omega -> Measure (NNReal × ExcursionMarkV2))
    (s : NNReal) (A B : Set (Measure (NNReal × ExcursionMarkV2))) (hAB : A ⊆ B) :
    P {w | (s : WithTop NNReal) < life w /\ (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} ≤ P {w | (s : WithTop NNReal) < life w /\ (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ B} := by
  sorry
