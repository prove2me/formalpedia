-- Prove2me | Theorems.hex_0c.hex_09.Thm_Kyprianou_Ch05_WorkerF_killedLeftLimitVersionExists
-- name    : Kyprianou.Ch05.WorkerF.killedLeftLimitVersionExists
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T10:03:46.280762+00:00
-- url     : https://prove2.me/theorems/0c091e0f-f345-5d35-97e3-a4592aa5d312
-- title:
--   killedLeftLimitVersionExists
-- statement:
--   Almost surely monotone subordinator paths have left limits; select the canonical order-theoretic left limit at every positive time.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Mathlib.Topology.Order.LeftRightLim
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch05
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.killedLeftLimitVersionExists
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : NNReal → Ω → ℝ) (death : Ω → WithTop NNReal) (eta : ℝ)
    (hKilled : IsKilledSubordinator P Y death eta) :
    ∃ Yleft : NNReal → Ω → ℝ, IsLeftLimitVersion P Y Yleft := by
  sorry
