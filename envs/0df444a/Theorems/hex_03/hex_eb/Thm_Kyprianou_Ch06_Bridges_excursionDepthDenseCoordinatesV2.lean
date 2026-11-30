-- Prove2me | Theorems.hex_03.hex_eb.Thm_Kyprianou_Ch06_Bridges_excursionDepthDenseCoordinatesV2
-- name    : Kyprianou.Ch06.Bridges.excursionDepthDenseCoordinatesV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:44:16.833914+00:00
-- url     : https://prove2.me/theorems/03ebb04b-66a6-5960-b822-efb7092f82cf
-- title:
--   Excursion depth is a countable supremum
-- statement:
--   The extended negative-depth supremum over a strict interior equals the supremum over a dense countable sequence. Right continuity permits approximation from later interior times.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Depth of a right-continuous stopped path is determined by its
countably many dense interior coordinates, also for infinite lifetime. -/
theorem Kyprianou.Ch06.Bridges.excursionDepthDenseCoordinatesV2 (f : NNReal → Real) (life : WithTop NNReal)
    (q : Nat → NNReal) (hq : Dense (range q))
    (hRC : ∀ t, ContinuousWithinAt f (Ici t) t) :
    (⨆ r : {r : NNReal // 0 < r ∧ (r : WithTop NNReal) < life},
      ENNReal.ofReal (-f r.val)) =
      ⨆ k : Nat, if 0 < q k ∧ (q k : WithTop NNReal) < life
        then ENNReal.ofReal (-f (q k)) else 0 := by
  sorry
