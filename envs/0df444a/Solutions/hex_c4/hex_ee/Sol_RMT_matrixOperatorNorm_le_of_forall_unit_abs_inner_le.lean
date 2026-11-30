-- Prove2me | solution 1 for RMT.matrixOperatorNorm_le_of_forall_unit_abs_inner_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:30:22.405401+00:00
-- url     : https://prove2.me/submissions/c88f8584-c8eb-4cff-8d02-10eeb897d166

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
namespace RMT
theorem _root_.solution {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x : EuclideanSpace ℝ (Fin n), ∀ y : EuclideanSpace ℝ (Fin m),
      ‖x‖ = 1 → ‖y‖ = 1 → |inner ℝ (A.toEuclideanLin x) y| ≤ B) :
    matrixOperatorNorm A ≤ B := by
  unfold matrixOperatorNorm
  refine ContinuousLinearMap.opNorm_le_of_re_inner_le hB ?_
  intro x y hx hy
  exact (le_abs_self _).trans (h x y hx hy)
end RMT
