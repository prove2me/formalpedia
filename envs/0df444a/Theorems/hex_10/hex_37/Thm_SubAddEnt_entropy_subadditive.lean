-- Prove2me | Theorems.hex_10.hex_37.Thm_SubAddEnt_entropy_subadditive
-- name    : SubAddEnt.entropy_subadditive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:21:52.142077+00:00
-- url     : https://prove2.me/theorems/1037ab83-770e-54b1-88d8-efa7eeacee1f
-- title:
--   Sub Add Ent: entropy subadditive
-- statement:
--   For a nonnegative measurable function f of n independent random variables,
--       the entropy is bounded by the sum of expected conditional entropies:
--
--       Ent(f) ≤ ∑_{i=0}^{n-1} E[Ent^{(i)}(f)]
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Subadditivity.lean#L1268-L1368
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Subadditivity.lean#L1268-L1368

import Definitions.hex_11.hex_4c.Def_SLT_GaussianLSI_SubAddEnt_Decomposition
import Definitions.hex_45.hex_51.Def_SLT_GaussianLSI_DualEntApp
import Definitions.hex_39.hex_f3.Def_SLT_GaussianLSI_SubAddEnt_Subadditivity
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators EReal
noncomputable section
open SubAddEnt
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs

theorem SubAddEnt.entropy_subadditive (f : (Fin n → Ω) → ℝ)
    (hf_meas : Measurable f)
    (hf_nn : 0 ≤ᵐ[μˢ] f)
    (hf_int : Integrable f μˢ)
    (hf_log_int : Integrable (fun x => f x * log (f x)) μˢ) :
    LogSobolev.entropy μˢ f ≤ ∑ i : Fin n, ∫ x, condEntExceptCoord (μs := μs) i f x ∂μˢ := by sorry
