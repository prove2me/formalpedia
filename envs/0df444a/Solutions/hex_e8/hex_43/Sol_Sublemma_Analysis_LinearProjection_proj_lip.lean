-- Prove2me | solution 1 for Sublemma.Analysis.LinearProjection.proj_lip
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T18:46:49.801307+00:00
-- url     : https://prove2.me/submissions/0f925507-3c22-4534-baa3-5021db10ccff

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Lipschitz
import Definitions.hex_6c.hex_3d.Def_Sublemma_Analysis_LinearProjection_defs
namespace Sublemma.Analysis.LinearProjection
theorem _root_.solution {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} : LipschitzWith 1 (proj (𝕜 := 𝕜) (n := n)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, NNReal.coe_one, one_mul]
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_castSucc (n := n)]
  simp only [proj]
  have := sq_nonneg (dist (x (Fin.last n)) (y (Fin.last n)))
  simp only [PiLp.toLp_apply] at *
  linarith
end Sublemma.Analysis.LinearProjection
