-- Prove2me | solution 1 for Mata2024.Bridges.discountedSourceStep
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:27:00.27622+00:00
-- url     : https://prove2.me/submissions/e87f57f9-5189-47d8-825f-dfd446b0f738

import Theorems.hex_55.hex_b5.Thm_Noba2021_Bridges_discountedStepFromUniformGenerator
import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem solution (T w p : ℝ → ℝ) (q δ e C : ℝ) (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    (he : 0 ≤ e) (hC : 0 ≤ C) (hmin : ∀ x ≥ 0, -C ≤ w x)
    (hApprox : ∀ x ≥ 0, T x-w x ≤ δ*(q*w x-p x+e)) :
    let E := δ*e + C*(Real.exp (q*δ)-(1+q*δ))
    0 ≤ E ∧ ∀ x ≥ 0, T x ≤ Real.exp (q*δ)*(w x+E-δ*(Real.exp (-q*δ)*p x)) := by
  let W (x : ℝ) := T x+δ*p x
  have H (x : ℝ) (hx : 0 ≤ x) : W x-w x ≤ δ*(q*w x+e) := by
    have H := hApprox x hx
    dsimp [W]
    nlinarith
  obtain ⟨h0,h1⟩ := Noba2021.Bridges.discountedStepFromUniformGenerator W w q δ e C hq hδ he hC hmin H
  refine ⟨h0,?_⟩
  intro x hx
  have H' := h1 x hx
  dsimp only [W] at H'
  have hc : Real.exp (q*δ)*Real.exp (-q*δ) = 1 := by rw [← Real.exp_add]; simp [neg_mul]
  have hcx : Real.exp (q*δ)*(δ*(Real.exp (-q*δ)*p x)) = δ*p x := by
    rw [mul_left_comm _ δ,←mul_assoc (Real.exp (q*δ)),hc,one_mul]
  rw [mul_sub,hcx]
  linarith
