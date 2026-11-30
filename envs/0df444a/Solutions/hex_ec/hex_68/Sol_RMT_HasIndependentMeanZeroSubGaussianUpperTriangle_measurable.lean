-- Prove2me | solution 1 for RMT.HasIndependentMeanZeroSubGaussianUpperTriangle.measurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:32:22.934928+00:00
-- url     : https://prove2.me/submissions/ed9deda3-9cf1-4906-9844-6c4b92f958ca

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.subtypeMask_apply


attribute [local simp] RMT.randomMatrix_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
namespace RMT
namespace HasIndependentMeanZeroSubGaussianUpperTriangle
theorem _root_.solution {n : ℕ}
    {A : Fin n → Fin n → Ω → ℝ} {μ : Measure Ω}
    (hA : HasIndependentMeanZeroSubGaussianUpperTriangle A μ) (i j : Fin n) :
    Measurable (A i j) := by
  by_cases hij : i ≤ j
  · exact hA.measurable_upper i j hij
  · have hji : j ≤ i := le_of_not_ge hij
    have h_eq : A i j = A j i := by
      funext ω
      exact hA.symmetric ω i j
    simpa [h_eq] using hA.measurable_upper j i hji
end HasIndependentMeanZeroSubGaussianUpperTriangle
end RMT
