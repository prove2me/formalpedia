-- Prove2me | Theorems.hex_46.hex_d5.Thm_firstLethalTailMarkEventFactorsThroughRestrictedMeasureV9
-- name    : firstLethalTailMarkEventFactorsThroughRestrictedMeasureV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:55:04.299076+00:00
-- url     : https://prove2.me/theorems/46d54428-48fe-588b-9dad-f9af6ebc524c
-- title:
--   Each joint survival and first-mark event is an observable of the lethal restriction alone
-- statement:
--   The event that the first lethal time exceeds a specified horizon and its optional mark belongs to a specified measurable set agrees almost surely with a measurable event of the lethal random measure. Both genuine marks and tests containing the cemetery mark are included.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Theorems.hex_9e.hex_b4.Thm_excursionSomeMeasurableEmbeddingV9
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem firstLethalTailMarkEventFactorsThroughRestrictedMeasureV9
    {W : Type} [MeasurableSpace W] (R : Measure W)
    (N : W → Measure (NNReal × ExcursionMarkV2)) (T : W → WithTop NNReal) (J : W → Option ExcursionMarkV2)
    (I : Set ExcursionMarkV2) (hI : MeasurableSet I) (v : Nat → NNReal)
    (hw : ∀ᵐ w ∂ R, (∀ t : NNReal, (t : WithTop NNReal) < T w ↔ N w (Ioc 0 t ×ˢ I) = 0) ∧
      (∀ B : Set ExcursionMarkV2, MeasurableSet B → (J w ∈ Option.some '' B ↔ ∃ k,
        N w (Ioc 0 (v k) ×ˢ (I ∩ B)) ≠ 0 ∧ N w (Ioc 0 (v k) ×ˢ (I ∩ Bᶜ)) = 0))) :
    ∀ (t : NNReal) (C : Set (Option ExcursionMarkV2)), MeasurableSet C →
      ∃ H : Set (Measure (NNReal × ExcursionMarkV2)), MeasurableSet H ∧
        {w | (t : WithTop NNReal) < T w ∧ J w ∈ C} =ᵐ[R] N ⁻¹' H := by sorry
