-- Prove2me | solution 1 for RMT.inner_conjTranspose_mul_self_toEuclideanLin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:53:57.340267+00:00
-- url     : https://prove2.me/submissions/bc445ba4-6f05-40da-bb69-2b90abacd29a

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_96.hex_bf.Thm_RMT_conjTranspose_mul_self_toEuclideanLin

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ ((A.conjTranspose * A).toEuclideanLin x) x =
      ‖A.toEuclideanLin x‖ ^ 2 := by
  rw [conjTranspose_mul_self_toEuclideanLin]
  rw [LinearMap.comp_apply]
  rw [LinearMap.adjoint_inner_left]
  rw [real_inner_self_eq_norm_sq]
end RMT
