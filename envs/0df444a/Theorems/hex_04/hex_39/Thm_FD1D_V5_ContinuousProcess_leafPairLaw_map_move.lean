-- Prove2me | Theorems.hex_04.hex_39.Thm_FD1D_V5_ContinuousProcess_leafPairLaw_map_move
-- name    : FD1D.V5.ContinuousProcess.leafPairLaw_map_move
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:34:18.136156+00:00
-- url     : https://prove2.me/theorems/0439d832-5a87-4ed3-adc4-422dbd19d964
-- title:
--   Continuous Process: leaf Pair Law map move
-- statement:
--   Forgetting the leaf pair after its move gives exactly one finite-kernel row.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L194-L216
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L194-L216

import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
import Definitions.hex_67.hex_63.Def_FD1D_KernelBridge
import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Definitions.hex_a8.hex_63.Def_FD1D_TrajectoryBridge
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory unitInterval
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}

theorem FD1D.V5.ContinuousProcess.leafPairLaw_map_move
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (s : SpatialState m) :
    (leafPairLaw (L := L) a ha hm s).map
        (fun p => InventoryState.move (spatialCount L s) p.1 p.2) =
      (Dynamics.kernel
        (L := L) (m := m) a ha hm).rowLaw (spatialCount L s) := by sorry
