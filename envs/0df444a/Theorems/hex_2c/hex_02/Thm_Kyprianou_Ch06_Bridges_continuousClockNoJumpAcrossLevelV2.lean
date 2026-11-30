-- Prove2me | Theorems.hex_2c.hex_02.Thm_Kyprianou_Ch06_Bridges_continuousClockNoJumpAcrossLevelV2
-- name    : Kyprianou.Ch06.Bridges.continuousClockNoJumpAcrossLevelV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:23:17.439179+00:00
-- url     : https://prove2.me/theorems/2c02875d-c053-5fa4-b568-ae17088c5c05
-- title:
--   Continuous clock cannot jump across a level
-- statement:
--   Continuity and an earlier observed level bound imply the clock is bounded by that level at the first possible crossing time.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Topology.Order.Monotone
open Set Filter Kyprianou.Ch06
open scoped NNReal Topology
set_option autoImplicit false

/-- A continuous clock cannot cross a fixed level by a jump at the first
strict inverse time. -/
theorem Kyprianou.Ch06.Bridges.continuousClockNoJumpAcrossLevelV2 {Omega : Type} (L : NNReal → Omega → NNReal)
    (w : Omega) (n t : NNReal) (h : Continuous (fun u => L u w))
    (hnt : n ≤ t) (hb : ∀ v, v < t → L v w ≤ L n w) :
    L t w ≤ L n w := by
  sorry
