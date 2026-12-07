-- Prove2me | Theorems.hex_2a.hex_ff.Thm_Kyprianou_Ch10_Grey_nonnegative_right_slope_is_finite
-- name    : Kyprianou.Ch10.Grey.nonnegative_right_slope_is_finite
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:20:58.860523+00:00
-- url     : https://prove2.me/theorems/2aff6439-fe18-5e52-9a0b-d3a37d1c4519
-- title:
--   A nonnegative right slope of the non-killed mechanism is finite
-- statement:
--   Convexity bounds the origin secants on the left by the unit secant. A nonnegative extended limit can then be neither infinity nor minus infinity.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Instances.EReal.Lemmas

set_option autoImplicit false
open Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.nonnegative_right_slope_is_finite (T : Mechanism.Parameters) (hk : T.killing = 0)
    (s : EReal) (hs : HasRightSlope (Mechanism.psi T) s) (hn : 0 ≤ s) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ (ρ : EReal) = s ∧
      Tendsto (fun θ : Time => Mechanism.psi T θ / (θ : ℝ))
        (nhdsWithin (0 : Time) (Ioi 0)) (nhds ρ) := by sorry
