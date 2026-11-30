-- Prove2me | solution 1 for RMT.singular_value_sandwich_probability_of_sampleCovarianceDeviationHdpScale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:03:59.379731+00:00
-- url     : https://prove2.me/submissions/ae0c5388-7e48-4045-b656-3b30f591f976

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_e1.hex_c9.Thm_RMT_singular_value_sandwich_of_sampleCovarianceDeviationOperatorNorm_le_max
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_11.hex_68.Thm_RMT_sampleCovarianceDeviationOperatorNorm_hdp_bound_of_pos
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
theorem _root_.solution
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {A : Fin m → Fin n → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hA : HasIndependentMeanZeroIsotropicSubGaussianRows A μ)
    {K B t : ℝ} (hK_def : K = maxMatrixRowSubGaussianPsi2Norm A μ)
    (hK : 0 < K) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hscale :
      2 * sampleCovarianceDeviationHdpScale m n K t ≤
        max (B / √(m : ℝ)) ((B / √(m : ℝ)) ^ 2)) :
    (μ {ω |
      √(m : ℝ) - B ≤ matrixSmallestSingularValue (randomMatrix A ω) ∧
        matrixSmallestSingularValue (randomMatrix A ω) ≤
          matrixLargestSingularValue (randomMatrix A ω) ∧
        matrixLargestSingularValue (randomMatrix A ω) ≤ √(m : ℝ) + B}).toReal ≥
      1 - 2 * exp (-(t ^ 2)) := by
  let covEvent : Set Ω :=
    {ω | sampleCovarianceDeviationOperatorNorm (randomMatrix A ω) ≤
      2 * sampleCovarianceDeviationHdpScale m n K t}
  let svEvent : Set Ω :=
    {ω |
      √(m : ℝ) - B ≤ matrixSmallestSingularValue (randomMatrix A ω) ∧
        matrixSmallestSingularValue (randomMatrix A ω) ≤
          matrixLargestSingularValue (randomMatrix A ω) ∧
        matrixLargestSingularValue (randomMatrix A ω) ≤ √(m : ℝ) + B}
  have hcov_prob :
      (μ covEvent).toReal ≥ 1 - 2 * exp (-(t ^ 2)) := by
    simpa [covEvent] using
      sampleCovarianceDeviationOperatorNorm_hdp_bound_of_pos
        (m := m) (n := n) hm hn (A := A) (μ := μ) hA hK_def hK t ht
  have hsubset : covEvent ⊆ svEvent := by
    intro ω hω
    have hdev :
        sampleCovarianceDeviationOperatorNorm (randomMatrix A ω) ≤
          max (B / √(m : ℝ)) ((B / √(m : ℝ)) ^ 2) :=
      hω.trans hscale
    exact singular_value_sandwich_of_sampleCovarianceDeviationOperatorNorm_le_max
      (m := m) (n := n) hm hn (randomMatrix A ω) hB hdev
  have hmono : (μ covEvent).toReal ≤ (μ svEvent).toReal :=
    ENNReal.toReal_mono (measure_ne_top μ svEvent) (measure_mono hsubset)
  have hsv : (μ svEvent).toReal ≥ 1 - 2 * exp (-(t ^ 2)) := by
    linarith
  simpa [svEvent] using hsv
end RMT
