-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.jointRestartKernel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:47:46.7572+00:00
-- url     : https://prove2.me/submissions/71cebd7b-56d6-4ce5-bd71-f90c03e97866

import Theorems.hex_39.hex_8f.Thm_Kyprianou_Ch09_McKean_exponentialResidualMeasure
import Theorems.hex_91.hex_f4.Thm_Kyprianou_Ch09_McKean_independentClockResidualKernel
import Theorems.hex_33.hex_65.Thm_Kyprianou_Ch09_McKean_stoppedPathProductKernel
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Nonnegative payoffs evaluated at a finite state/future mark may use
a fresh independent future path and fresh horizon after the stopping mark.
The formula includes the q=0 infinite horizon. -/
theorem solution {Ω A S : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace S] (μ : Measure Ω) (ρ : Measure S) [SFinite ρ]
    (M : Measure (WithTop ℝ≥0)) [IsProbabilityMeasure M]
    (q : ℝ) (hM : ∀ s : ℝ≥0, M (Ioi (s : WithTop ℝ≥0)) =
      ENNReal.ofReal (Real.exp (-q * (s : ℝ))))
    (U : Ω → A) (Z : Ω → S) (hU : Measurable U) (hZ : Measurable Z)
    (hLaw : μ.map (fun ω => (U ω, Z ω)) = (μ.map U).prod ρ)
    (T : A → ℝ≥0) (hT : Measurable T)
    (H : (A × S) × WithTop ℝ≥0 → ℝ≥0∞) (hH : Measurable H) :
    let B := {p : Ω × WithTop ℝ≥0 | (T (U p.1) : WithTop ℝ≥0) < p.2}
    (∫⁻ p, B.indicator (fun w => H ((U w.1,Z w.1),
       w.2 - (T (U w.1) : WithTop ℝ≥0))) p ∂(μ.prod M)) =
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-q * (T (U ω) : ℝ))) *
      (∫⁻ z, ∫⁻ e, H ((U ω,z), e) ∂M ∂ρ) ∂μ := by
  intro B
  let a := fun t : ℝ≥0 => ENNReal.ofReal (Real.exp (-q * (t : ℝ)))
  let b := fun u : A => a (T u)
  let G := fun p : Ω × WithTop ℝ≥0 => H ((U p.1,Z p.1), p.2)
  have ha : Measurable a := (Real.measurable_exp.comp
    (measurable_const.mul continuous_subtype_val.measurable)).ennreal_ofReal
  have hG : Measurable G := hH.comp ((hU.prodMk hZ).prodMap measurable_id)
  have hc := Kyprianou.Ch09.McKean.independentClockResidualKernel μ M a
    (Kyprianou.Ch09.McKean.exponentialResidualMeasure M q hM) (T ∘ U)
    (hT.comp hU) G hG
  change (∫⁻ p, B.indicator (fun w => H ((U w.1,Z w.1),
      w.2 - (T (U w.1) : WithTop ℝ≥0))) p ∂(μ.prod M)) =
    ∫⁻ ω, b (U ω) * (∫⁻ e, H ((U ω,Z ω),e) ∂M) ∂μ at hc
  rw [hc]
  exact Kyprianou.Ch09.McKean.stoppedPathProductKernel μ ρ M U Z
    hU.aemeasurable hZ.aemeasurable hLaw b (ha.comp hT) H hH
