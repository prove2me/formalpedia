-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.population_conditioned_laplace_on_history
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T13:16:46.498323+00:00
-- url     : https://prove2.me/submissions/84b3aac6-52e2-44ef-bc75-e3f16da59d9f

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Theorems.hex_5a.hex_3a.Thm_Kyprianou_Ch10_Grey_population_natural_past
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (IsPopulationConditioning populationDensity)

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (ρ : ℝ) (x : Time) (C : Conditioning.CandidateLaw Ω)
    (hC : IsPopulationConditioning Y ρ x C) (t θ : Time) (ht : 0 < t) :
    Conditioning.conditionedLaplace C Y.process t θ =
      ∫⁻ w, expNegMass θ (Y.process t w) ∂(Y.law x).withDensity (populationDensity Y ρ x t) := by
  have hmd : (naturalPast Y t) ≤ m := (Kyprianou.Ch10.Grey.population_natural_past (m := m) Y).2.1 t
  let Q : @Measure Ω m := @Measure.withDensity Ω m (Y.law x) (@populationDensity Ω m Y ρ x t)
  have hEq : C.tilted.trim hmd = Q.trim hmd := by
    refine @Measure.ext Ω (naturalPast Y t) _ _ ?_
    intro A hA
    rw [trim_measurableSet_eq hmd hA,trim_measurableSet_eq hmd hA,
      withDensity_apply _ (hmd A hA)]
    exact hC.2.2 t A ht (hC.2.1 t ▸ hA)
  have hG : Measurable (expNegMass θ) := by
    unfold expNegMass
    exact Measurable.ite (measurableSet_singleton ⊤) measurable_const (by fun_prop)
  have hf : Measurable[(naturalPast Y t)] (fun w => expNegMass θ (Y.process t w)) :=
    hG.comp ((Kyprianou.Ch10.Grey.population_natural_past (m := m) Y).2.2 t t le_rfl)
  unfold Conditioning.conditionedLaplace
  rw [← lintegral_trim hmd hf, hEq,lintegral_trim hmd hf]
