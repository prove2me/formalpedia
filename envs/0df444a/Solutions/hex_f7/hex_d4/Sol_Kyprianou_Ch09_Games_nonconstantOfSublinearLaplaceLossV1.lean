-- Prove2me | solution 1 for Kyprianou.Ch09.Games.nonconstantOfSublinearLaplaceLossV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T01:21:30.54078+00:00
-- url     : https://prove2.me/submissions/99ef5aee-7bb2-4992-a1f7-6e73760f5d8c

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory Filter
set_option autoImplicit false

/-- Strictly sublinear log-Laplace losses at 1 and 2 exclude an almost
surely constant random jump loss. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (S : Ω → ℝ) (J₁ J₂ : ℝ)
    (h₁ : (∫ w, Real.exp (-S w) ∂P) = Real.exp (-J₁))
    (h₂ : (∫ w, Real.exp (-(2:ℝ)*S w) ∂P) = Real.exp (-J₂))
    (hJ : J₂ < 2*J₁) : ∀ c : ℝ, ¬ (S =ᵐ[P] fun _ => c) := by
  intro c hc
  have he₁ : (fun w => Real.exp (-S w)) =ᵐ[P] fun _ => Real.exp (-c) :=
    hc.mono fun _ h => by simp only [h]
  have he₂ : (fun w => Real.exp (-(2:ℝ)*S w)) =ᵐ[P] fun _ => Real.exp (-(2:ℝ)*c) :=
    hc.mono fun _ h => by simp only [h]
  rw [integral_congr_ae he₁, integral_const] at h₁
  rw [integral_congr_ae he₂, integral_const] at h₂
  have h1 : Real.exp (-c) = Real.exp (-J₁) := by simpa [measureReal_def] using h₁
  have h2 : Real.exp (-(2:ℝ)*c) = Real.exp (-J₂) := by simpa [measureReal_def] using h₂
  have h1' := Real.exp_injective h1
  have h2' := Real.exp_injective h2
  linarith
