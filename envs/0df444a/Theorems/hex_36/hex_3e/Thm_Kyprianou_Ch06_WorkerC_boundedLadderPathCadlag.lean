-- Prove2me | Theorems.hex_36.hex_3e.Thm_Kyprianou_Ch06_WorkerC_boundedLadderPathCadlag
-- name    : Kyprianou.Ch06.WorkerC.boundedLadderPathCadlag
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T19:01:30.40716+00:00
-- url     : https://prove2.me/theorems/363e8050-1576-5bfd-9954-bfb6d1539e74
-- title:
--   The actual finite ladder path clamped at a surviving horizon is monotone cadlag
-- statement:
--   For every cadlag chronological path and any clock whose strict inverse is finite at a given level, clamping the inverse chronological and running-maximum height coordinates at that level gives nondecreasing cadlag paths with finite left limits.
-- source:
--   Kyprianou (2006), Theorem 6.10; deterministic surviving-horizon path regularity.

import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Theorems.hex_f0.hex_c2.Thm_AvramDividend_Classical_runningSup_right_continuous_of_right_continuous
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Mathlib.Topology.Order.LeftRightLim
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.boundedLadderPathCadlag {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (w : Omega) (H : NNReal)
    (hfin : inverseLocalTime L H w ≠ ⊤)
    (hpath : ∀ t : NNReal, ContinuousWithinAt (fun u => X u w) (Ici t) t ∧
      (t = 0 ∨ ∃ x : Real, Tendsto (fun u => X u w) (nhdsWithin t (Iio t)) (nhds x))) :
    let Y : NNReal → NNReal × NNReal := fun s =>
      let u := (inverseLocalTime L (min s H) w).untopD 0
      (u,(runningMaximum X u w).toNNReal)
    Monotone (fun s => (Y s).1) ∧ Monotone (fun s => (Y s).2) ∧
      ∀ t : NNReal, ContinuousWithinAt Y (Ici t) t ∧
        (t = 0 ∨ ∃ x : NNReal × NNReal, Tendsto Y (nhdsWithin t (Iio t)) (nhds x)) := by
  sorry
