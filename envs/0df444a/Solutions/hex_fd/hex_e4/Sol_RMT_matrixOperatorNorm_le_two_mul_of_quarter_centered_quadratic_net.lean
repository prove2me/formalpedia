-- Prove2me | solution 1 for RMT.matrixOperatorNorm_le_two_mul_of_quarter_centered_quadratic_net
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:57:24.122704+00:00
-- url     : https://prove2.me/submissions/76fafa28-3956-4961-93f3-b75f7058443a

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_0d.hex_bd.Thm_RMT_matrixOperatorNorm_le_of_centered_quadratic_net

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {n : ℕ} {u : ℝ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA_symm : A.IsSymm)
    (N : CenteredMatrixBilinearNet n n (1 / 4)) (hu : 0 ≤ u)
    (hnet : ∀ x ∈ N.domainNet, |inner ℝ (A.toEuclideanLin x) x| ≤ u) :
    matrixOperatorNorm A ≤ 2 * u := by
  have h :=
    matrixOperatorNorm_le_of_centered_quadratic_net (A := A) (hA_symm := hA_symm) (N := N)
      (by norm_num : 0 ≤ (1 / 4 : ℝ)) (by norm_num : 2 * (1 / 4 : ℝ) < 1) hu hnet
  calc
    matrixOperatorNorm A ≤ u / (1 - 2 * (1 / 4 : ℝ)) := h
    _ = 2 * u := by ring
end RMT
