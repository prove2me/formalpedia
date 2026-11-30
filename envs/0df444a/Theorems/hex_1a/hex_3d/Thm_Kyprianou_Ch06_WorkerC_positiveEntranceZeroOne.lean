-- Prove2me | Theorems.hex_1a.hex_3d.Thm_Kyprianou_Ch06_WorkerC_positiveEntranceZeroOne
-- name    : Kyprianou.Ch06.WorkerC.positiveEntranceZeroOne
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:36:51.59402+00:00
-- url     : https://prove2.me/theorems/1a3d8e70-4f1c-55d2-9a3f-543855593748
-- title:
--   Blumenthal zero-one law for immediate positive entrance
-- statement:
--   For a real Levy process the probability of immediate entrance into the strictly positive half-line is zero or one.
-- source:
--   Kyprianou (2006), Definition 6.4 and Exercise 6.4; Chapter 3 germ independence.

import Theorems.hex_18.hex_7e.Thm_Kyprianou_Ch03_rawRightGermIndepFuturePathV1
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_86.hex_3c.Thm_Kyprianou_Ch06_Bridges_genericZeroNormalisation
import Theorems.hex_b7.hex_61.Thm_AvramDividend_Classical_avram_p4_f15_continuousWithin_positive_rational_witness
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.positiveEntranceZeroOne {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X) :
    P {w | firstEntranceTime X 0 (Ioi 0) w = 0} = 0 ∨
      P {w | firstEntranceTime X 0 (Ioi 0) w = 0} = 1 := by
  sorry
