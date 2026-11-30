-- Prove2me | Theorems.hex_37.hex_a4.Thm_SubAddEnt_condExpFirstK_integrable
-- name    : SubAddEnt.condExpFirstK_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:17:50.748299+00:00
-- url     : https://prove2.me/theorems/37a479bf-9813-5570-ba8a-8616eae066ae
-- title:
--   Sub Add Ent: cond Exp First K integrable
-- statement:
--   Integrability of condExpFirstK: if f is integrable, so is condExpFirstK k f.
--       This follows from Fubini and the triangle inequality.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Subadditivity.lean#L163-L183
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Subadditivity.lean#L163-L183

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

theorem SubAddEnt.condExpFirstK_integrable (k : Fin (n + 1)) (f : (Fin n → Ω) → ℝ)
    (hf_int : Integrable f μˢ) :
    Integrable (condExpFirstK (μs := μs) k f) μˢ := by sorry
