-- Prove2me | solution 1 for RMT.sampleCovarianceDeviationOperatorNorm_tail_le_of_row_subgaussian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:02:48.090232+00:00
-- url     : https://prove2.me/submissions/056a873b-a50f-4e7b-a550-2ef4fac7be8c

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_36.hex_dc.Thm_RMT_exists_quarter_centeredMatrixBilinearNet
import Theorems.hex_38.hex_a7.Thm_RMT_centeredMatrixBilinearNet_domain_card_le_seventeen_pow
import Theorems.hex_5d.hex_fa.Thm_RMT_sampleCovarianceDeviationOperatorNorm_tail_of_quarter_centered_quadratic_net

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
    {K u : ℝ} (hK_def : K = maxMatrixRowSubGaussianPsi2Norm A μ)
    (hK : 0 < K) (hu : 0 < u) :
    (μ {ω | 2 * u < sampleCovarianceDeviationOperatorNorm (randomMatrix A ω)}).toReal ≤
      2 * 17 ^ n *
        exp (-(1 / (4 * hdpHansonWrightConstant)) *
          min (((m : ℝ) * u) ^ 2 / (K ^ 4 * (m : ℝ))) (((m : ℝ) * u) / K ^ 2)) := by
  obtain ⟨N, hN_domain, _hN_codomain⟩ := exists_quarter_centeredMatrixBilinearNet n n
  have htail :=
    sampleCovarianceDeviationOperatorNorm_tail_of_quarter_centered_quadratic_net
      (m := m) (n := n) hm (A := A) (μ := μ) N hA hK_def hK hu
  have hcard :=
    centeredMatrixBilinearNet_domain_card_le_seventeen_pow hn N hN_domain
  have hfactor :
      2 * (N.domainNet.card : ℝ) *
          exp (-(1 / (4 * hdpHansonWrightConstant)) *
            min (((m : ℝ) * u) ^ 2 / (K ^ 4 * (m : ℝ))) (((m : ℝ) * u) / K ^ 2)) ≤
        2 * 17 ^ n *
          exp (-(1 / (4 * hdpHansonWrightConstant)) *
            min (((m : ℝ) * u) ^ 2 / (K ^ 4 * (m : ℝ))) (((m : ℝ) * u) / K ^ 2)) := by
    have hleft : 2 * (N.domainNet.card : ℝ) ≤ 2 * 17 ^ n :=
      mul_le_mul_of_nonneg_left hcard (by norm_num : (0 : ℝ) ≤ 2)
    exact mul_le_mul_of_nonneg_right hleft (le_of_lt (exp_pos _))
  exact htail.trans hfactor
end RMT
