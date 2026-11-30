-- Prove2me | Theorems.hex_0e.hex_cf.Thm_integrable_ciSup_abs_of_fintype_subGaussian
-- name    : integrable_ciSup_abs_of_fintype_subGaussian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:06:34.961402+00:00
-- url     : https://prove2.me/theorems/0ecf1ad4-8201-5658-bb80-966d617a1c02
-- title:
--   integrable ci Sup abs of fintype sub Gaussian: integrable ci Sup abs of fintype sub Gaussian
-- statement:
--   A finite supremum of absolute values of a sub-Gaussian family is integrable.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L387-L392
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L387-L392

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

theorem integrable_ciSup_abs_of_fintype_subGaussian {Ω : Type*} [MeasurableSpace Ω]
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {Y : ι → Ω → ℝ} {σ_sq : ι → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    (h_sg : ∀ i, IsSubGaussian (Y i) (σ_sq i) μ) :
    Integrable (fun x => ⨆ i, |Y i x|) μ := by sorry
