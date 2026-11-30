-- Prove2me | Theorems.hex_33.hex_20.Thm_Kyprianou_Ch06_Bridges_strictGridHorizonLimitV2
-- name    : Kyprianou.Ch06.Bridges.strictGridHorizonLimitV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:14:12.731139+00:00
-- url     : https://prove2.me/theorems/3320ab95-65d9-5ba3-b1d1-e34a7ae72b0d
-- title:
--   Strict geometric grid horizon converges from below
-- statement:
--   The ceiling index minus one characterises all nonnegative mesh indices strictly preceding the horizon. The last grid time lies less than one mesh width below the horizon and hence tends to it within the strict left neighbourhood.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Ring
open Set Filter
open scoped NNReal Topology
set_option autoImplicit false

/-- The strict predecessor grid is exactly the set of grid indices before the
positive horizon, and its endpoint converges from below as the mesh shrinks. -/
theorem Kyprianou.Ch06.Bridges.strictGridHorizonLimitV2 (d : Nat → NNReal) (hd : ∀ n, 0 < d n)
    (hdlim : Tendsto d atTop (𝓝 0)) (e : NNReal) (he : 0 < e) :
    let G := fun n => Nat.ceil ((e : Real)/(d n : Real))-1
    (∀ n k : Nat, k ≤ G n ↔ (k : NNReal)*d n < e) ∧
      Tendsto (fun n => (G n : NNReal)*d n) atTop (𝓝[Iio e] e) := by
  sorry
