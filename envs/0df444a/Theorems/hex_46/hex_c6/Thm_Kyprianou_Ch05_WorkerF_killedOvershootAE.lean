-- Prove2me | Theorems.hex_46.hex_c6.Thm_Kyprianou_Ch05_WorkerF_killedOvershootAE
-- name    : Kyprianou.Ch05.WorkerF.killedOvershootAE
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:18:07.099138+00:00
-- url     : https://prove2.me/theorems/46c636d1-7ecc-401a-84c0-aa25c9e26ed2
-- title:
--   killedOvershootAE
-- statement:
--   Evaluation at the finite clock preserves a.e. measurability via a joint version.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_35.hex_dc.Def_Kyprianou_Ch05_TailRatioClassL
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch05
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.killedOvershootAE
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : NNReal → Ω → ℝ) (death : Ω → WithTop NNReal) (eta x : ℝ)
    (hKilled : IsKilledSubordinator P Y death eta) (hx : 0 ≤ x) :
    NullMeasurableSet {w | PassageFinite Y death x w} P ∧
      AEMeasurable (passageOvershoot Y death x) P  := by
  sorry
