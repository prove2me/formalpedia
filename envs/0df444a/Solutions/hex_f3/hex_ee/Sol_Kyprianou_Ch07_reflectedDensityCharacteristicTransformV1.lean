-- Prove2me | solution 1 for Kyprianou.Ch07.reflectedDensityCharacteristicTransformV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T17:00:14.594344+00:00
-- url     : https://prove2.me/submissions/d6177402-ef47-4e1c-b837-a74a48c4ec74

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

/-- Reflection of a density is the pushforward under negation and reverses
    the argument of its characteristic transform. -/
theorem solution (F : ℝ → ENNReal) (hF : Measurable F) :
    Measure.map (fun x : ℝ => -x) (volume.withDensity F) =
      volume.withDensity (fun x => F (-x)) ∧
    ∀ θ : ℝ, charFun (volume.withDensity (fun x => F (-x))) θ =
      charFun (volume.withDensity F) (-θ) := by
  classical
  have hPres : MeasurePreserving (fun x : ℝ => -x) volume volume :=
    Measure.measurePreserving_neg volume
  have hNeg : Measurable (fun x : ℝ => -x) := measurable_neg
  have hMap : Measure.map (fun x : ℝ => -x) (volume.withDensity F) =
      volume.withDensity (fun x => F (-x)) := by
    ext S hS
    rw [Measure.map_apply hNeg hS,withDensity_apply _ (hNeg hS),withDensity_apply _ hS,
      ← lintegral_indicator (hNeg hS),← lintegral_indicator hS]
    have hm : Measurable (S.indicator (fun x => F (-x))) :=
      (hF.comp hNeg).indicator hS
    rw [← hPres.lintegral_comp hm]
    apply lintegral_congr
    intro x
    by_cases hx : -x ∈ S <;> simp [hx,Set.mem_preimage]
  refine ⟨hMap,?_⟩
  intro θ
  rw [← hMap,charFun_apply_real,charFun_apply_real,
    integral_map hNeg.aemeasurable (by fun_prop)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  push_cast
  congr 1
  ring
