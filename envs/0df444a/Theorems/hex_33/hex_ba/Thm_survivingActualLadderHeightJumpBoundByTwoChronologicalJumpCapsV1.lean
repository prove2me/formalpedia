-- Prove2me | Theorems.hex_33.hex_ba.Thm_survivingActualLadderHeightJumpBoundByTwoChronologicalJumpCapsV1
-- name    : survivingActualLadderHeightJumpBoundByTwoChronologicalJumpCapsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T20:09:13.238825+00:00
-- url     : https://prove2.me/theorems/33ba74b3-40d4-5923-a15b-8dc9a7430d56
-- title:
--   A bounded chronological jump cap bounds surviving ladder-height jumps
-- statement:
--   Consider a right-continuous real path with left limits and a nondecreasing local time supported at maximum contacts. If every chronological upward jump is at most K, then the ladder height, evaluated at the strict inverse local-time clock, has upward jump at most 2K at any surviving positive local-time level where it has a left limit.
-- source:
--   Kyprianou (2006), Exercise 7.1(i), deterministic ladder path support

import Mathlib
import Theorems.hex_80.hex_fa.Thm_Kyprianou_Ch06_Bridges_clockPlateauInteriorNoContactV2
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false


open Kyprianou.Ch06

theorem survivingActualLadderHeightJumpBoundByTwoChronologicalJumpCapsV1
    {Omega : Type} (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal) (w : Omega)
    (hRC : ∀ t, ContinuousWithinAt (fun r => X r w) (Ici t) t)
    (hB : ∀ t, BddAbove ((fun r => X r w) '' Icc (0:NNReal) t))
    (hL : HasLocalTimeSupportAtMaximum X L w) (hLm : Monotone (fun t => L t w))
    (K : ℝ) (hK : 0 ≤ K)
    (hLeft : ∀ t, 0 < t → ∃ z : ℝ, Tendsto (fun r => X r w) (nhdsWithin t (Iio t)) (𝓝 z))
    (hJump : ∀ t, 0 < t → ∀ z : ℝ,
      Tendsto (fun r => X r w) (nhdsWithin t (Iio t)) (𝓝 z) → X t w ≤ z+K)
    (u : NNReal) (hu : 0 < u) (hFin : inverseLocalTime L u w ≠ ⊤)
    (C : ℝ) (hLim : Tendsto (fun r : NNReal =>
      runningMaximum X ((inverseLocalTime L r w).untopD 0) w) (nhdsWithin u (Iio u)) (𝓝 C)) :
    runningMaximum X ((inverseLocalTime L u w).untopD 0) w ≤ C+2*K := by
  sorry
