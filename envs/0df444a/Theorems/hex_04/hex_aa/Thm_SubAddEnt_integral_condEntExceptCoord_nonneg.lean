-- Prove2me | Theorems.hex_04.hex_aa.Thm_SubAddEnt_integral_condEntExceptCoord_nonneg
-- name    : SubAddEnt.integral_condEntExceptCoord_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:21:17.932705+00:00
-- url     : https://prove2.me/theorems/04aa0791-be1a-5bd7-800b-c67fd0b74784
-- title:
--   Sub Add Ent: integral cond Ent Except Coord nonneg
-- statement:
--   Nonnegativity of expected conditional entropy
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Decomposition.lean#L106-L123
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Decomposition.lean#L106-L123

import Definitions.hex_06.hex_0e.Def_SLT_GaussianLSI_SubAddEnt_Basic
import Definitions.hex_11.hex_4c.Def_SLT_GaussianLSI_SubAddEnt_Decomposition
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
open SubAddEnt
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs

theorem SubAddEnt.integral_condEntExceptCoord_nonneg (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_nn : 0 ≤ᵐ[μˢ] f)
    (hf_int : Integrable f μˢ)
    (hf_log_int : Integrable (fun x => f x * log (f x)) μˢ) :
    0 ≤ ∫ x, condEntExceptCoord (μs := μs) i f x ∂μˢ := by sorry
