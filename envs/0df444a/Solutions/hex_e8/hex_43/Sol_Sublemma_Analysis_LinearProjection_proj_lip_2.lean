-- Prove2me | solution 2 for Sublemma.Analysis.LinearProjection.proj_lip
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T18:49:13.971769+00:00
-- url     : https://prove2.me/submissions/2996a88f-cc79-4e31-8a63-b43db9b1381e

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Lipschitz
import Definitions.hex_6c.hex_3d.Def_Sublemma_Analysis_LinearProjection_defs

open Sublemma.Analysis.LinearProjection

theorem solution {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} : LipschitzWith 1 (proj (𝕜 := 𝕜) (n := n)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
