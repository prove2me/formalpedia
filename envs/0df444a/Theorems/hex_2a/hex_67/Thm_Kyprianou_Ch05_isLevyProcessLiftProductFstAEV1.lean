-- Prove2me | Theorems.hex_2a.hex_67.Thm_Kyprianou_Ch05_isLevyProcessLiftProductFstAEV1
-- name    : Kyprianou.Ch05.isLevyProcessLiftProductFstAEV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:52:15.23518+00:00
-- url     : https://prove2.me/theorems/2a67b993-cc63-4a8e-9d91-45a7f0a3a530
-- title:
--   isLevyProcessLiftProductFstAEV1
-- statement:
--   Lift each independent increment family and the stationary increment laws along the measure-preserving product projection. The path regularity event also pulls back along the projection.
-- source:
--   Kyprianou (2006), Exercise 5.5(iv), independent killing

import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem Kyprianou.Ch05.isLevyProcessLiftProductFstAEV1
    {Omega Lambda : Type} [MeasurableSpace Omega] [MeasurableSpace Lambda]
    (P : Measure Omega) (Q : Measure Lambda)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (Y : NNReal → Omega → ℝ) (hY : IsLevyProcess Y P) :
    IsLevyProcess (fun t (p : Omega × Lambda) => Y t p.1) (P.prod Q) := by sorry
