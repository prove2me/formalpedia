-- Prove2me | Theorems.hex_13.hex_a7.Thm_Kyprianou_Ch05_exercise52ArrivalMarkSequenceIndepV1
-- name    : Kyprianou.Ch05.exercise52ArrivalMarkSequenceIndepV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-26T18:50:42.416348+00:00
-- url     : https://prove2.me/theorems/13a7ae0d-23c9-51c7-b41f-ca848bbc5368
-- title:
--   Arrival and mark sequences are independent
-- statement:
--   The arrival and mark sequence random variables are independent.
-- source:
--   Kyprianou (2006), Exercise 5.2(ii)

import Mathlib
import Definitions.hex_74.hex_7d.Def_levy_foundations_jumpCount
import Definitions.hex_6e.hex_44.Def_levy_foundations_arrival
import Definitions.hex_6a.hex_1c.Def_LeanLevy_Processes_CompoundPoisson
import Definitions.hex_c0.hex_c9.Def_Kyprianou_Ch05_RenewalEpochProcess
import Definitions.hex_b8.hex_7a.Def_levy_foundations_isCompoundPoissonDriver
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_42.hex_f5.Def_Kyprianou_Ch05_RiskConditionalPassage
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Set
open Kyprianou.Ch05

theorem Kyprianou.Ch05.exercise52ArrivalMarkSequenceIndepV1
    {Lambda : Type} [MeasurableSpace Lambda] (Q : Measure Lambda)
    [IsProbabilityMeasure Q] (arrival marks : ℕ → Lambda → ℝ)
    (F : Measure ℝ) [IsProbabilityMeasure F]
    (hd : LevyFoundations.IsCompoundPoissonDriver arrival marks 1 F Q) :
    IndepFun (fun w n => arrival n w) (fun w n => marks n w) Q := by
  sorry
