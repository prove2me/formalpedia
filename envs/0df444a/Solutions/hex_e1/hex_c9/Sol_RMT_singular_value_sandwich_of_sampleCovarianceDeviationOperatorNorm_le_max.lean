-- Prove2me | solution 1 for RMT.singular_value_sandwich_of_sampleCovarianceDeviationOperatorNorm_le_max
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:58:17.429201+00:00
-- url     : https://prove2.me/submissions/458869eb-a53a-4607-8311-d36573da97fc

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_a4.hex_37.Thm_RMT_matrixSmallestSingularValue_le_largest
import Theorems.hex_a9.hex_86.Thm_RMT_matrixSingularValue_bounds_of_sampleCovarianceDeviationOperatorNorm_le_max
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.subtypeMask_apply



set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hdev : sampleCovarianceDeviationOperatorNorm A ≤
      max (B / √(m : ℝ)) ((B / √(m : ℝ)) ^ 2)) :
    √(m : ℝ) - B ≤ matrixSmallestSingularValue A ∧
      matrixSmallestSingularValue A ≤ matrixLargestSingularValue A ∧
        matrixLargestSingularValue A ≤ √(m : ℝ) + B := by
  have hsmall :=
    matrixSingularValue_bounds_of_sampleCovarianceDeviationOperatorNorm_le_max
      (m := m) (n := n) (k := n - 1) hm A hB hdev (by omega)
  have hlarge :=
    matrixSingularValue_bounds_of_sampleCovarianceDeviationOperatorNorm_le_max
      (m := m) (n := n) (k := 0) hm A hB hdev hn
  exact ⟨by simpa [matrixSmallestSingularValue] using hsmall.1,
    matrixSmallestSingularValue_le_largest A,
    by simpa [matrixLargestSingularValue] using hlarge.2⟩
end RMT
