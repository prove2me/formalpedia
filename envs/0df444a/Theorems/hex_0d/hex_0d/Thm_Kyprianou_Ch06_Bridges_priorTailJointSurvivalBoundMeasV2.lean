-- Prove2me | Theorems.hex_0d.hex_0d.Thm_Kyprianou_Ch06_Bridges_priorTailJointSurvivalBoundMeasV2
-- name    : Kyprianou.Ch06.Bridges.priorTailJointSurvivalBoundMeasV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T02:32:53.073753+00:00
-- url     : https://prove2.me/theorems/0d0de038-22b1-557d-9137-8c0c70d3a625
-- title:
--   Joint prior-tail survival events are bounded by survival
-- statement:
--   The probability of surviving past label s with the prior configuration in A and the shifted tail triple in B is bounded by the survival probability past s.
-- source:
--   Kyprianou (2006), Theorem 6.15, strict-tail regeneration e7998f18: joint prior-tail events refine the survival event; needed to bound factorisation terms uniformly.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorTailJointSurvivalBoundMeasV2
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (life : Omega -> WithTop NNReal)
    (term : Omega -> Option ExcursionMarkV2)
    (config : Omega -> Measure (NNReal × ExcursionMarkV2))
    (s : NNReal) (A : Set (Measure (NNReal × ExcursionMarkV2))) (B : Set (WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2))) :
    P {w | (s : WithTop NNReal) < life w /\ (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A /\ ((if life w = ⊤ then ⊤ else (((life w).untopD 0 - s : NNReal) : WithTop NNReal)), term w, ((config w).restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a => (a.1 - s, a.2))) ∈ B} ≤ P {w | (s : WithTop NNReal) < life w} := by
  sorry
