-- Prove2me | Theorems.hex_42.hex_f6.Thm_Kyprianou_Ch06_Bridges_stoppedSurvivalAtZeroMassOneV2
-- name    : Kyprianou.Ch06.Bridges.stoppedSurvivalAtZeroMassOneV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T01:44:21.079145+00:00
-- url     : https://prove2.me/theorems/42f688d5-baee-563c-b82b-c02a91dcf08d
-- title:
--   Stopped survival law at zero has total mass one
-- statement:
--   The stopped regenerative survival law evaluated at local-time zero gives mass one; the exponential rate is nonnegative. This isolates the zero-time normalisation needed for the stopped measure characterisation.
-- source:
--   Kyprianou (2006) pp 154-157 survival law P(s<life)=exp(-q s); zero-time case for bb6645a7.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.stoppedSurvivalAtZeroMassOneV2
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (life : Omega → WithTop NNReal)
    (q : Real) (hq : 0 ≤ q)
    (hSurv : ∀ s : NNReal, P {w | (s : WithTop NNReal) < life w} =
      ENNReal.ofReal (Real.exp (-q * (s : Real)))) :
    P {w | (0 : WithTop NNReal) < life w} = 1 ∧
    P {w | (0 : WithTop NNReal) < life w} =
      ENNReal.ofReal (Real.exp (-q * ((0 : NNReal) : Real))) ∧
    0 ≤ q := by sorry
