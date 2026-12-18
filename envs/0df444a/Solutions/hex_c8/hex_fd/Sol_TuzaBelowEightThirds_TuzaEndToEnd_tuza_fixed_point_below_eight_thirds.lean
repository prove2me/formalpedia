-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.tuza_fixed_point_below_eight_thirds
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:49:12.210786+00:00
-- url     : https://prove2.me/submissions/d7dd1e57-517d-4882-983a-1cbb559f6e48

import Mathlib.Analysis.Real.Sqrt
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Theorems.hex_af.hex_cc.Thm_TuzaBelowEightThirds_TuzaEndToEnd_tuza_fixed_point_cluster_bound

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem solution
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (tau G : ℝ) ≤ ((85 + Real.sqrt 382633) / 264 : ℝ) * (nu G : ℝ) := by
  have h := tuza_fixed_point_cluster_bound G
  have hc : (0 : ℝ) ≤ (cDelta G : ℝ) := Nat.cast_nonneg _
  linarith
