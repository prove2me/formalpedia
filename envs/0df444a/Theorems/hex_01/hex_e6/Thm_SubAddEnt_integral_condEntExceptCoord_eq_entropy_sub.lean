-- Prove2me | Theorems.hex_01.hex_e6.Thm_SubAddEnt_integral_condEntExceptCoord_eq_entropy_sub
-- name    : SubAddEnt.integral_condEntExceptCoord_eq_entropy_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:51:26.537641+00:00
-- url     : https://prove2.me/theorems/01e67470-7df0-558d-99f2-bb6b8039b1b7
-- title:
--   Sub Add Ent: integral cond Ent Except Coord eq entropy sub
-- statement:
--   E[Ent^{(i)}(f)] = Ent(f) - Ent(E^{(i)}[f]).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Decomposition.lean#L94-L103
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Decomposition.lean#L94-L103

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

theorem SubAddEnt.integral_condEntExceptCoord_eq_entropy_sub (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_int : Integrable f μˢ)
    (hf_log_int : Integrable (fun x => f x * log (f x)) μˢ)
    (hEf_log_int : Integrable (fun x => condExpExceptCoord (μs := μs) i f x *
                                        log (condExpExceptCoord (μs := μs) i f x)) μˢ) :
    ∫ x, condEntExceptCoord (μs := μs) i f x ∂μˢ =
    LogSobolev.entropy μˢ f -
    LogSobolev.entropy μˢ (condExpExceptCoord (μs := μs) i f) := by sorry
