-- Prove2me | solution 1 for IsSubGaussian.integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:51:59.250209+00:00
-- url     : https://prove2.me/submissions/e8ae6ea9-af4d-4ce0-9563-c9109b10481a

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Order.OrderClosed
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Theorems.hex_91.hex_dc.Thm_IsSubGaussian_integrable_exp_mul

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Metric Filter
open scoped ENNReal BigOperators NNReal Topology
noncomputable section
universe u v
variable {Ω : Type u} [MeasurableSpace Ω] {A : Type v} [PseudoMetricSpace A]
namespace IsSubGaussian
theorem _root_.solution {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {σ_sq : ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    (h_sg : IsSubGaussian X σ_sq μ) :
    Integrable X μ := by
  obtain ⟨_, h_mgf⟩ := h_sg
  have h_exp_pos := h_mgf.integrable_exp_mul 1
  have h_exp_neg := h_mgf.integrable_exp_mul (-1)
  refine' Integrable.mono' _ _ _
  · exact fun ω => Real.exp (X ω) + Real.exp (-X ω)
  · exact Integrable.add (by simpa using h_exp_pos) (by simpa using h_exp_neg)
  · exact h_mgf.aestronglyMeasurable
  · filter_upwards [] with ω using
      abs_le.mpr
        ⟨by
          linarith [Real.add_one_le_exp (X ω), Real.add_one_le_exp (-X ω),
            Real.exp_pos (X ω), Real.exp_pos (-X ω)],
        by
          linarith [Real.add_one_le_exp (X ω), Real.add_one_le_exp (-X ω),
            Real.exp_pos (X ω), Real.exp_pos (-X ω)]⟩
end IsSubGaussian
