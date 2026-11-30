-- Prove2me | Theorems.hex_0e.hex_4d.Thm_integrable_ciSup_of_fintype_subGaussian
-- name    : integrable_ciSup_of_fintype_subGaussian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:06:28.781752+00:00
-- url     : https://prove2.me/theorems/0e4dc74e-2eb3-554e-9ba7-a9840da4c0ea
-- title:
--   integrable ci Sup of fintype sub Gaussian: integrable ci Sup of fintype sub Gaussian
-- statement:
--   A finite supremum of a sub-Gaussian family is integrable.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L379-L384
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L379-L384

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

theorem integrable_ciSup_of_fintype_subGaussian {Ω : Type*} [MeasurableSpace Ω]
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {Y : ι → Ω → ℝ} {σ_sq : ι → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    (h_sg : ∀ i, IsSubGaussian (Y i) (σ_sq i) μ) :
    Integrable (fun x => ⨆ i, Y i x) μ := by sorry
