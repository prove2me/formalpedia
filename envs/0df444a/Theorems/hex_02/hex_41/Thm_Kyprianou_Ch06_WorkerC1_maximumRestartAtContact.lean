-- Prove2me | Theorems.hex_02.hex_41.Thm_Kyprianou_Ch06_WorkerC1_maximumRestartAtContact
-- name    : Kyprianou.Ch06.WorkerC1.maximumRestartAtContact
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T05:00:43.114882+00:00
-- url     : https://prove2.me/theorems/02410bd7-1d9d-5237-b827-b974635c4f4c
-- title:
--   Running maximum and contacts restart at any maximum contact
-- statement:
--   For a real path bounded above on compact intervals, at any time when the path equals its running maximum the subsequent running maximum of the restarted increments is the original running maximum minus its value at the restart. Maximum contacts translate exactly under this shift.
-- source:
--   Kyprianou (2006), Theorem 6.7, pathwise contact restart.

import Mathlib
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
open Set Kyprianou.Ch06
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.maximumRestartAtContact
    {Omega : Type} (X : NNReal → Omega → Real) (w : Omega)
    (s : NNReal) (hs : X s w = runningMaximum X s w)
    (hb : ∀ t, BddAbove ((fun r => X r w) '' Icc 0 t)) :
    ∀ t : NNReal,
      let Y : NNReal → Omega → Real := fun r v => X (s+r) v - X s v
      runningMaximum Y t w = runningMaximum X (s+t) w - X s w ∧
      (t ∈ MaximumContactTimes Y w ↔ s+t ∈ MaximumContactTimes X w) := by
  sorry
