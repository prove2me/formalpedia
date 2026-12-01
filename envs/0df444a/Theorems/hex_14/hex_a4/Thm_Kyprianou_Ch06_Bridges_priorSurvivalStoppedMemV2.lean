-- Prove2me | Theorems.hex_14.hex_a4.Thm_Kyprianou_Ch06_Bridges_priorSurvivalStoppedMemV2
-- name    : Kyprianou.Ch06.Bridges.priorSurvivalStoppedMemV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T00:46:48.948314+00:00
-- url     : https://prove2.me/theorems/14a477df-4060-53ba-9251-2029364250dd
-- title:
--   Prior survival event lies in stopped sigma-algebra
-- statement:
--   If the prior trace on each stopped level is observable by that time, the joint survival-prior event belongs to the stopped sigma-algebra.
-- source:
--   Stopped-measurability reduction for Theorem 6.15 strict-tail regeneration; isolates the adaptedness obligation.

import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorSurvivalStoppedMemV2
    {Omega : Type} [MeasurableSpace Omega]
    (F : NNReal → MeasurableSpace Omega)
    (T : Omega → WithTop NNReal) (hT : IsStopTime F T)
    (prior : Omega → Measure (NNReal × ExcursionMarkV2))
    (A : Set (Measure (NNReal × ExcursionMarkV2)))
    (hAdapt : ∀ t : NNReal, @MeasurableSet Omega (F t) ({w : Omega | prior w ∈ A} ∩ {w : Omega | T w ≤ (t : WithTop NNReal)})) :
    @MeasurableSet Omega (InformationAtStop F T) {w : Omega | T w ≠ ⊤ ∧ prior w ∈ A} := by sorry
