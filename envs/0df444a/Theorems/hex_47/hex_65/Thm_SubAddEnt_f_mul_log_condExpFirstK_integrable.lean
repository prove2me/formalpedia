-- Prove2me | Theorems.hex_47.hex_65.Thm_SubAddEnt_f_mul_log_condExpFirstK_integrable
-- name    : SubAddEnt.f_mul_log_condExpFirstK_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:17:52.771143+00:00
-- url     : https://prove2.me/theorems/4765d73c-f4f7-5bb7-8973-d59a2bbd3cda
-- title:
--   Sub Add Ent: f mul log cond Exp First K integrable
-- statement:
--   Integrability of f * log(T) where T = condExpFirstK k f.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Subadditivity.lean#L311-L447
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Subadditivity.lean#L311-L447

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

theorem SubAddEnt.f_mul_log_condExpFirstK_integrable (k : Fin (n + 1)) (f : (Fin n → Ω) → ℝ)
    (hf_meas : Measurable f)
    (hf_nn : 0 ≤ᵐ[μˢ] f)
    (hf_int : Integrable f μˢ)
    (hf_log_int : Integrable (fun x => f x * log (f x)) μˢ) :
    Integrable (fun x => f x * log (condExpFirstK (μs := μs) k f x)) μˢ := by sorry
