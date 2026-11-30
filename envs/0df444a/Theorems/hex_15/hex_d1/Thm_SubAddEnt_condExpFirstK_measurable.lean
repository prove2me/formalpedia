-- Prove2me | Theorems.hex_15.hex_d1.Thm_SubAddEnt_condExpFirstK_measurable
-- name    : SubAddEnt.condExpFirstK_measurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:17:51.51646+00:00
-- url     : https://prove2.me/theorems/15d121f1-8818-5c90-81b0-060be10f3189
-- title:
--   Sub Add Ent: cond Exp First K measurable
-- statement:
--   Measurability of condExpFirstK: if f is measurable, so is condExpFirstK k f.
--       This follows from Fubini measurability for parametric integrals.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Subadditivity.lean#L187-L208
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Subadditivity.lean#L187-L208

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

theorem SubAddEnt.condExpFirstK_measurable (k : Fin (n + 1)) (f : (Fin n → Ω) → ℝ)
    (hf_meas : Measurable f) :
    Measurable (condExpFirstK (μs := μs) k f) := by sorry
