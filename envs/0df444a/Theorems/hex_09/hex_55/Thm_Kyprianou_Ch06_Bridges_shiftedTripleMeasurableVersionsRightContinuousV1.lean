-- Prove2me | Theorems.hex_09.hex_55.Thm_Kyprianou_Ch06_Bridges_shiftedTripleMeasurableVersionsRightContinuousV1
-- name    : Kyprianou.Ch06.Bridges.shiftedTripleMeasurableVersionsRightContinuousV1
-- status  : Open
-- author  : @WillR
-- created : 2026-12-03T06:12:41.647907+00:00
-- url     : https://prove2.me/theorems/09555312-0aaa-52d3-bc98-42868c6b27f8
-- title:
--   Jointly measurable shifted triples for right-continuous local time
-- statement:
--   For a Levy process and a measurable right-continuous local-time clock, construct jointly measurable shifted path triples, valid for every extended shift almost surely and agreeing with the original triple at zero.
-- source:
--   Source-faithful right-continuous extension of WorkerC3.shiftedTripleMeasurableVersions; supports the stopped-information regeneration proof.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_79.hex_f3.Thm_Kyprianou_Ch06_WorkerC1_rawDrawdownOnCadlagPaths
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_f0.hex_c2.Thm_AvramDividend_Classical_runningSup_right_continuous_of_right_continuous
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.shiftedTripleMeasurableVersionsRightContinuousV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : ∀ t, Measurable (L t))
    (hLRC : ∀ᵐ w ∂P, ∀ t : NNReal,
      ContinuousWithinAt (fun u : NNReal => L u w) (Ici t) t) :
    ∃ V : Omega × WithTop NNReal → NNReal → Real × Real × NNReal,
      (∀ t, Measurable (fun z => V z t)) ∧
      (∀ᵐ w ∂P, ∀ T : WithTop NNReal,
        V (w,T) = ShiftedLocalTimeTriple X L (fun _ => T) w) ∧
      (∀ᵐ w ∂P, V (w,0) = OriginalLocalTimeTriple X L w) := by sorry
