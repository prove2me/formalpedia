-- Prove2me | solution 1 for RMT.matrixOperatorNorm_conjTranspose
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:57:19.851309+00:00
-- url     : https://prove2.me/submissions/b2bfe6d2-106d-4437-9b06-3267b36b7da3

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixOperatorNorm A.conjTranspose = matrixOperatorNorm A := by
  unfold matrixOperatorNorm
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [LinearMap.adjoint_toContinuousLinearMap]
  exact ContinuousLinearMap.adjoint.norm_map A.toEuclideanLin.toContinuousLinearMap
end RMT
