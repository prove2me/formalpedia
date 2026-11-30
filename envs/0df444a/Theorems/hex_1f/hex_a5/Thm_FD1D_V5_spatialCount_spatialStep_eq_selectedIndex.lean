-- Prove2me | Theorems.hex_1f.hex_a5.Thm_FD1D_V5_spatialCount_spatialStep_eq_selectedIndex
-- name    : FD1D.V5.spatialCount_spatialStep_eq_selectedIndex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:35:38.033061+00:00
-- url     : https://prove2.me/theorems/1fa553cc-8238-58f0-bb14-b338dce40584
-- title:
--   V5: spatial Count spatial Step eq selected Index
-- statement:
--   Away from demand zero, the deleted leaf is the policy's selected index.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousState.lean#L274-L286
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousState.lean#L274-L286

import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory
open FD1D.V5

theorem FD1D.V5.spatialCount_spatialStep_eq_selectedIndex
    (L : ℕ) (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (fallback : Fin m) (s : SpatialState m)
    (z : unitInterval × unitInterval) (hz : (z.1 : ℝ) ≠ 0) :
    spatialCount L (spatialStep L a fallback s z) =
      InventoryState.move (spatialCount L s)
        ((Dynamics.stateDyadicMass a (spatialCount L s)).selectedIndex
          (z.1 : ℝ))
        (DyadicMass.uniformArrivalLeaf L (z.2 : ℝ)) := by sorry
