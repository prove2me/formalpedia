-- Prove2me | solution 1 for strictTruncationLevyJumpIntegralUnderPositiveSpatialDilationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T21:37:40.880285+00:00
-- url     : https://prove2.me/submissions/2b95928a-c4e4-4a8c-bf60-4d5e570ae09e

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution
    (ν : Measure ℝ) (r θ : ℝ)
    (hJ : Integrable
      (fun z : ℝ => (if |r*z| < 1 then r*z else 0) - r*(if |z| < 1 then z else 0)) ν)
    (hK : Integrable (fun z : ℝ => Complex.exp (Complex.I*(↑((r*θ)*z):ℂ)) - 1 -
      Complex.I*(↑((r*θ)*(if |z| < 1 then z else 0)):ℂ)) ν) :
    let T (z : ℝ) := if |z| < 1 then z else 0
    let K (ξ z : ℝ) := Complex.exp (Complex.I*(↑(ξ*z):ℂ)) - 1 - Complex.I*(↑(ξ*T z):ℂ)
    (∫ z, K θ z ∂(ν.map (fun z : ℝ => r*z))) =
      (∫ z, K (r*θ) z ∂ν) -
        Complex.I*(↑(θ*(∫ z, T (r*z)-r*T z ∂ν)):ℂ) := by
  let T (z : ℝ) := if |z| < 1 then z else 0
  let K (ξ z : ℝ) := Complex.exp (Complex.I*(↑(ξ*z):ℂ)) - 1 - Complex.I*(↑(ξ*T z):ℂ)
  let C (z : ℝ) := T (r*z)-r*T z
  change (∫ z, K θ z ∂(ν.map (fun z : ℝ => r*z))) =
    (∫ z, K (r*θ) z ∂ν) - Complex.I*(↑(θ*(∫ z, C z ∂ν)):ℂ)
  have hT : Measurable T := by
    exact Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const)
      measurable_id measurable_const
  have hM : Measurable (K θ) := by unfold K; fun_prop
  rw [integral_map (by fun_prop : Measurable (fun z : ℝ => r*z)).aemeasurable hM.aestronglyMeasurable]
  have hE : (fun z : ℝ => K θ (r*z)) = fun z : ℝ => K (r*θ) z - Complex.I*(↑(θ*C z):ℂ) := by
    funext z
    have he : θ*(r*z) = (r*θ)*z := by ring
    simp only [K,he,C]
    push_cast
    ring
  have hJC : Integrable (fun z : ℝ => (↑(θ*C z):ℂ)) ν :=
    (hJ.const_mul θ).ofReal
  have hIE : Integrable (fun z : ℝ => Complex.I*(↑(θ*C z):ℂ)) ν :=
    hJC.const_mul Complex.I
  rw [hE,integral_sub hK hIE,integral_const_mul,integral_complex_ofReal,integral_const_mul]
