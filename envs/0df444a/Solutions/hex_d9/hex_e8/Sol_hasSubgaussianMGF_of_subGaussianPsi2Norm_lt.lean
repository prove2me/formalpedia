-- Prove2me | solution 1 for hasSubgaussianMGF_of_subGaussianPsi2Norm_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:06:12.861146+00:00
-- url     : https://prove2.me/submissions/b23568b0-fc07-4e24-8417-e48edb1d534c

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Order.OrderClosed
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Theorems.hex_ab.hex_de.Thm_hasSubgaussianMGF_mono_param
import Theorems.hex_5a.hex_f8.Thm_exists_hasSubGaussianPsi2Bound_lt

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Metric Filter
open scoped ENNReal BigOperators NNReal Topology
noncomputable section
universe u v
variable {Ω : Type u} [MeasurableSpace Ω] {A : Type v} [PseudoMetricSpace A]
theorem _root_.solution {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {μ : Measure Ω} {R : ℝ}
    (hfin : HasFiniteSubGaussianPsi2Norm X μ)
    (hR : subGaussianPsi2Norm X μ < R) :
    HasSubgaussianMGF X ⟨R ^ 2, sq_nonneg R⟩ μ := by
  obtain ⟨K, hK, hKR⟩ := exists_hasSubGaussianPsi2Bound_lt hfin hR
  have hRpos : 0 < R := lt_trans hK.1 hKR
  have hsq : K ^ 2 ≤ R ^ 2 :=
    (sq_le_sq₀ hK.1.le hRpos.le).2 hKR.le
  exact hasSubgaussianMGF_mono_param hK.2 (by
    change K ^ 2 ≤ R ^ 2
    exact hsq)
