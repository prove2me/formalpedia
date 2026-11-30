-- Prove2me | Theorems.hex_3d.hex_b0.Thm_Kyprianou_Ch07_Bridges_stationaryMaximalUnitIncrementLaw
-- name    : Kyprianou.Ch07.Bridges.stationaryMaximalUnitIncrementLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:16:10.992874+00:00
-- url     : https://prove2.me/theorems/3db0e9ab-8397-53ec-9fdb-d68b590d8815
-- title:
--   Maximal unit increments are almost surely measurable and identically distributed
-- statement:
--   Choose a dense countable time sequence containing zero and one. The proved dense-coordinate representation expresses each maximal increment as the same measurable functional of the shifted path. The proved stationary whole-path law then gives the common marginal law of every unit-block maximum. This establishes almost-sure measurability without requiring a complete probability space.
-- source:
--   Kyprianou (2006), Exercise 7.2, stationarity of unit-block oscillations.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_66.hex_84.Def_Kyprianou_Ch07_UnitTimeOscillationObservables
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.stationaryMaximalUnitIncrementLaw {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : Kyprianou.Ch06.IsRealLevyProcess P X) :
    (∀ n : Nat, AEMeasurable (Kyprianou.Ch07.maximalUnitIncrement X n) P) ∧
    (∀ n : Nat, P.map (Kyprianou.Ch07.maximalUnitIncrement X n) =
      P.map (Kyprianou.Ch07.maximalUnitIncrement X 0)) := by
  sorry
