-- Prove2me | Theorems.hex_19.hex_5a.Thm_SubAddEnt_condExpExceptCoord_mul_log_ge
-- name    : SubAddEnt.condExpExceptCoord_mul_log_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:51:10.075463+00:00
-- url     : https://prove2.me/theorems/195aa961-c3b0-5e23-89e2-8553296d8308
-- title:
--   Sub Add Ent: cond Exp Except Coord mul log ge
-- statement:
--   The Sub Add Ent construction uses the cond Exp Except Coord mul log ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Basic.lean#L83-L91
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Basic.lean#L83-L91

import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Definitions.hex_06.hex_0e.Def_SLT_GaussianLSI_SubAddEnt_Basic
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
open SubAddEnt
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs

theorem SubAddEnt.condExpExceptCoord_mul_log_ge (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_nn_slice : ∀ x, ∀ᵐ y ∂(μs i), 0 ≤ f (Function.update x i y))
    (hf_slice_int : ∀ x, Integrable (fun y => f (Function.update x i y)) (μs i))
    (hf_log_slice_int : ∀ x, Integrable (fun y => f (Function.update x i y) *
                                          log (f (Function.update x i y))) (μs i))
    (x : Fin n → Ω) :
    condExpExceptCoord (μs := μs) i f x * log (condExpExceptCoord (μs := μs) i f x) ≤
    condExpExceptCoord (μs := μs) i (fun z => f z * log (f z)) x := by sorry
