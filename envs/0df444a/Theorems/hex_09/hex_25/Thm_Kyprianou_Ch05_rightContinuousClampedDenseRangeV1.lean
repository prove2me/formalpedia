-- Prove2me | Theorems.hex_09.hex_25.Thm_Kyprianou_Ch05_rightContinuousClampedDenseRangeV1
-- name    : Kyprianou.Ch05.rightContinuousClampedDenseRangeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:48:09.13516+00:00
-- url     : https://prove2.me/theorems/092528d4-ead8-4a66-8828-cf31f4a15793
-- title:
--   Right-continuous closed range equals clamped dense countable range
-- statement:
--   A dense grid clamped to T contains points arbitrarily close to each t in [0,T] from the right. Right continuity puts every path value in the closure of the clamped grid values. The reverse inclusion follows because all clamped times are in the horizon.
-- source:
--   Bretagnolle (1971), Theorem 3; measurable closed ranges

import Mathlib
open MeasureTheory Set Function Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.rightContinuousClampedDenseRangeV1
    (f : ℝ≥0 → ℝ) (grid : ℕ → ℝ≥0) (hd : DenseRange grid) (T : ℝ≥0)
    (hr : ∀ t, ContinuousWithinAt f (Ici t) t) :
    closure (f '' Icc 0 T) = closure (range (fun n => f (min (grid n) T))) := by sorry
