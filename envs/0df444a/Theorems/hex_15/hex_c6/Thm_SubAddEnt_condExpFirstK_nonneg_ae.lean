-- Prove2me | Theorems.hex_15.hex_c6.Thm_SubAddEnt_condExpFirstK_nonneg_ae
-- name    : SubAddEnt.condExpFirstK_nonneg_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:17:50.761768+00:00
-- url     : https://prove2.me/theorems/15c6059b-56fe-515e-8ca5-42e56e8aa669
-- title:
--   Sub Add Ent: cond Exp First K nonneg ae
-- statement:
--   For a.e. x, condExpFirstK k f x ≥ 0 when f ≥ 0 a.e.
--       This follows from Fubini: the slice f(x_{<k}, ·) ≥ 0 a.e. on coordinates ≥ k.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Subadditivity.lean#L128-L159
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Subadditivity.lean#L128-L159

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

theorem SubAddEnt.condExpFirstK_nonneg_ae (k : Fin (n + 1)) (f : (Fin n → Ω) → ℝ)
    (hf_nn : 0 ≤ᵐ[μˢ] f) :
    0 ≤ᵐ[μˢ] condExpFirstK (μs := μs) k f := by sorry
