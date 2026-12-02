-- Prove2me | solution 1 for GlobalTheory.FrameSumBound.isUpq_submatrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:23:57.12809+00:00
-- url     : https://prove2.me/submissions/135da10c-6b82-458f-bd01-558425b71c66

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_43.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SumBoundStatementPfC
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_c3.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpCStatementPfA
import Definitions.hex_91.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_IsUpqSubmatrix
import Theorems.hex_93.hex_3a.Thm_GlobalTheory_FrameSumBound_sgn_submatrix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.FrameSumBound
namespace GlobalTheory.FrameSumBound
theorem _root_.solution {r p : ℕ} (hp : p ≤ r) {g : Matrix (Fin r) (Fin r) ℂ}
    (hg : gᵀ * (Matrix.diagonal fun a : Fin r => ((sgn p (a : ℕ) : ℝ) : ℂ)) * g.map (starRingEnd ℂ) =
      Matrix.diagonal fun a : Fin r => ((sgn p (a : ℕ) : ℝ) : ℂ)) :
    IsUpq (g.submatrix (swapIdx hp) (swapIdx hp)) := by
  set J : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun a : Fin r => ((sgn p (a : ℕ) : ℝ) : ℂ) with hJ
  have hJT : Jᵀ = J := Matrix.diagonal_transpose _
  have h1 : gᴴ * J * g = J := by
    have := congrArg Matrix.transpose hg
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hJT,
      ← Matrix.mul_assoc] at this
    exact this
  have h2 : Jf (r - p) p = -(J.submatrix (swapIdx hp) (swapIdx hp)) := by
    rw [hJ, sgn_submatrix, neg_neg]
  unfold IsUpq
  rw [h2, Matrix.conjTranspose_submatrix, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h1]
end GlobalTheory.FrameSumBound
