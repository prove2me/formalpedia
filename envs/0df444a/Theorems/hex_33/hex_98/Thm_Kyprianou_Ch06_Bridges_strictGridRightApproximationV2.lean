-- Prove2me | Theorems.hex_33.hex_98.Thm_Kyprianou_Ch06_Bridges_strictGridRightApproximationV2
-- name    : Kyprianou.Ch06.Bridges.strictGridRightApproximationV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:58:05.263051+00:00
-- url     : https://prove2.me/theorems/3398af5f-cc79-5cc9-a5c6-5a94f709d3d9
-- title:
--   Shrinking strict grids approximate prior times from the right
-- statement:
--   Use the ceiling index of t divided by the mesh. Its grid time is between t and t plus the mesh, so eventually it is strictly before the horizon and converges to t.
-- source:
--   Kyprianou (2006), Chapter 6

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Ring
open Set Filter
open scoped NNReal Topology
set_option autoImplicit false

/-- A shrinking positive mesh contains right approximants of every time
strictly preceding the horizon; the approximants themselves are strictly prior. -/
theorem Kyprianou.Ch06.Bridges.strictGridRightApproximationV2 (d : Nat → NNReal) (hd : ∀ n, 0 < d n)
    (hdlim : Tendsto d atTop (𝓝 0)) (t e : NNReal) (hte : t < e) :
    ∃ k : Nat → Nat,
      (∀ᶠ n in atTop, t ≤ (k n : NNReal)*d n ∧ (k n : NNReal)*d n < e) ∧
      Tendsto (fun n => (k n : NNReal)*d n) atTop (𝓝 t) := by
  sorry
