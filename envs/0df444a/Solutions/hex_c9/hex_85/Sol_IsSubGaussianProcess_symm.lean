-- Prove2me | solution 1 for IsSubGaussianProcess.symm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:49:48.925191+00:00
-- url     : https://prove2.me/submissions/2e5d79aa-a8ff-4e97-be3a-c5250931dbdd

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Order.OrderClosed
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Metric Filter
open scoped ENNReal BigOperators NNReal Topology
noncomputable section
universe u v
variable {Ω : Type u} [MeasurableSpace Ω] {A : Type v} [PseudoMetricSpace A]
namespace IsSubGaussianProcess
theorem _root_.solution {μ : Measure Ω} {X : A → Ω → ℝ} {σ : ℝ}
    (h : IsSubGaussianProcess μ X σ) (s t : A) (l : ℝ) :
    μ[fun ω => exp (l * (X t ω - X s ω))] ≤ exp (l^2 * σ^2 * (dist t s)^2 / 2) :=
  h t s l
end IsSubGaussianProcess
