-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.tuza_upgraded_bootstrapped_nonempty_cluster
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:48:36.800042+00:00
-- url     : https://prove2.me/submissions/8974be46-c172-4e57-93a5-fde6111b15b6

import Mathlib.Analysis.Real.Sqrt
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Theorems.hex_20.hex_5b.Thm_TuzaBelowEightThirds_TuzaEndToEnd_tuza_fixed_point_nonempty_cluster

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem solution
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnu : 1 ≤ nu G) :
    1149087 * tau G + 43527 ≤ 3062375 * nu G := by
  have hfix := tuza_fixed_point_nonempty_cluster G hnu
  have hrat : ((85 + Real.sqrt 382633) / 264 : ℝ) ≤ 3062375 / 1149087 := by
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 382633 by norm_num)
    have hnn := Real.sqrt_nonneg (382633 : ℝ)
    nlinarith
  have hnu_nn : (0 : ℝ) ≤ (nu G : ℝ) := Nat.cast_nonneg _
  have hmul :
      (1149087 : ℝ) * (tau G : ℝ) + 43526 + 1 / 44 ≤ (3062375 : ℝ) * (nu G : ℝ) := by
    nlinarith
  have hstrict_int : (1149087 * tau G + 43526 : ℤ) < (3062375 * nu G : ℤ) := by
    have : ((1149087 * tau G + 43526 : ℤ) : ℝ) < ((3062375 * nu G : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  omega
