-- Prove2me | solution 1 for Kyprianou.Ch05.bivariateLawEqOfProjectionCharV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T22:37:27.443075+00:00
-- url     : https://prove2.me/submissions/7262d61c-e526-47fd-8b2e-3765de237c2c

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Theorems.hex_2a.hex_b4.Thm_Kyprianou_Ch05_bivariateMeasureEqOfLaplaceV1
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
set_option autoImplicit false

theorem solution
    (μ ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ z ∂μ, 0 ≤ z.1 ∧ 0 ≤ z.2)
    (hchar : ∀ a b : ℝ, 0 < a → 0 < b → ∀ u : ℝ,
      charFun (μ.map (fun z => a*z.1+b*z.2)) u =
      charFun (ν.map (fun z => a*z.1+b*z.2)) u) : μ = ν := by
  apply Kyprianou.Ch05.bivariateMeasureEqOfLaplaceV1 μ ν hμ
  intro a b ha hb
  let p : ℝ × ℝ → ℝ := fun z => a*z.1+b*z.2
  have hp : Measurable p := by fun_prop
  have he : μ.map p = ν.map p := by
    apply Measure.ext_of_charFun
    funext u
    exact hchar a b ha hb u
  have hf : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-x))) := by fun_prop
  have h := congrArg (fun M : Measure ℝ => ∫⁻ x, ENNReal.ofReal (Real.exp (-x)) ∂M) he
  rw [lintegral_map hf hp,lintegral_map hf hp] at h
  convert h using 2 <;> simp [p] <;> ring

