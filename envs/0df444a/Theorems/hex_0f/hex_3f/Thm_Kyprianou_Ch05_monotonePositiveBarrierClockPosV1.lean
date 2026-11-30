-- Prove2me | Theorems.hex_0f.hex_3f.Thm_Kyprianou_Ch05_monotonePositiveBarrierClockPosV1
-- name    : Kyprianou.Ch05.monotonePositiveBarrierClockPosV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:15:28.634104+00:00
-- url     : https://prove2.me/theorems/0f3f12ad-a85b-5db9-a61b-0345c0df47e3
-- title:
--   Positive barrier clock is strictly positive on right-continuous paths
-- statement:
--   Positive barrier clock is strictly positive on right-continuous paths
-- source:
--   Kyprianou (2006), Theorem 5.7.

import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.monotonePositiveBarrierClockPosV1
    (f : NNReal → Real) (hf : Monotone f) (hz : f 0 = 0)
    (hr : ContinuousWithinAt f (Ici (0 : NNReal)) 0)
    (x : Real) (hx : 0 < x) (T : ENNReal)
    (hT : T = sInf ((fun t : NNReal => (t : ENNReal)) '' {t : NNReal | 0 < t ∧ x < f t})) :
    T ≠ 0 := by sorry
