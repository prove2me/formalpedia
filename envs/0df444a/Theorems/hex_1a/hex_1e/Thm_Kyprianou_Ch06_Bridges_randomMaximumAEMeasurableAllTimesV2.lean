-- Prove2me | Theorems.hex_1a.hex_1e.Thm_Kyprianou_Ch06_Bridges_randomMaximumAEMeasurableAllTimesV2
-- name    : Kyprianou.Ch06.Bridges.randomMaximumAEMeasurableAllTimesV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:44:14.94391+00:00
-- url     : https://prove2.me/theorems/1a1e304e-3f0f-572f-9fbb-742374fef260
-- title:
--   Running maximum at an arbitrary finite random time
-- statement:
--   Patch zero time to a positive deterministic time and use the proved positive random-time maximum theorem; at zero the maximum is X_0.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The running maximum at any almost surely measurable finite random time
is almost surely measurable, including a possible atom at time zero. -/
theorem Kyprianou.Ch06.Bridges.randomMaximumAEMeasurableAllTimesV2 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (T : Omega → NNReal) (hT : AEMeasurable T P) :
    AEMeasurable (fun w => runningMaximum X (T w) w) P := by
  sorry
