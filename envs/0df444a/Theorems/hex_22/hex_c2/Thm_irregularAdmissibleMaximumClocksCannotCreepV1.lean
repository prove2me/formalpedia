-- Prove2me | Theorems.hex_22.hex_c2.Thm_irregularAdmissibleMaximumClocksCannotCreepV1
-- name    : irregularAdmissibleMaximumClocksCannotCreepV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:50:10.852734+00:00
-- url     : https://prove2.me/theorems/22c250c0-7e7d-5d09-bcf5-3c945ad5ab60
-- title:
--   Irregular marked maximum clocks exclude upward creeping
-- statement:
--   For an admissible local-time clock at the running maximum, if zero is irregular for the closed upper half-line, the positive-level first strict passage probability with zero overshoot is zero.
-- source:
--   Kyprianou (2006), Chapter 7, Lemma 7.10 proof

import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Tactic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open Set Filter Kyprianou.Ch05 Kyprianou.Ch06
open scoped NNReal Topology
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal

theorem irregularAdmissibleMaximumClocksCannotCreepV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (F : NNReal → MeasurableSpace Ω)
    (L : NNReal → Ω → NNReal) (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hI : IsIrregularFor P X 0 (Ici 0)) (x : ℝ) (hx : 0 < x) :
    creepingProbability P X (fun _ => ⊤) x = 0 := by sorry
