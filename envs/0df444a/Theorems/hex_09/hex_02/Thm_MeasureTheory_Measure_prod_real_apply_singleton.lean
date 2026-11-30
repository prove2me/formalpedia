-- Prove2me | Theorems.hex_09.hex_02.Thm_MeasureTheory_Measure_prod_real_apply_singleton
-- name    : MeasureTheory.Measure.prod_real_apply_singleton
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T14:30:16.407796+00:00
-- url     : https://prove2.me/theorems/09029921-33ff-451b-8f07-89f9a6d9db90
-- title:
--   Measure: prod real apply singleton
-- statement:
--   The Measure construction uses the prod real apply singleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/ZhangYeungInequality/PFR/Mathlib/MeasureTheory/Measure/Prod.lean#L45-L48
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/ZhangYeungInequality/PFR/Mathlib/MeasureTheory/Measure/Prod.lean#L45-L48

module
public import Mathlib.MeasureTheory.Measure.Prod
public import Definitions.hex_18.hex_a0.Def_LeanPool_ZhangYeungInequality_PFR_Mathlib_MeasureTheory_Measure_Prod
set_option autoImplicit true
@[expose] public section
public section
open Function
open scoped ENNReal NNReal
open MeasureTheory MeasureTheory.Measure
variable {Ω α β γ : Type*} [MeasurableSpace Ω]
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {X : Ω → α} {Y : Ω
    → β} {Z : Ω → γ}

theorem MeasureTheory.Measure.prod_real_apply_singleton {α β : Type*} {_ : MeasurableSpace α} {_ : MeasurableSpace β}
    (μ : Measure α) (ν : Measure β) [SigmaFinite ν] (x : α × β) :
    (μ.prod ν).real {x} = μ.real {x.1} * ν.real {x.2} := by sorry
