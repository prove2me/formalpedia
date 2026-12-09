-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.initialDividendExpectationBudget
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:58:20.344783+00:00
-- url     : https://prove2.me/submissions/e14ac342-d1fb-437a-8b05-36ff465e72c5

import Theorems.hex_92.hex_13.Thm_Renaud2019_Parisian_Bridges_initialDividendFundedGradient
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : ℝ → ℝ) (x R α : ℝ) (hf : Differentiable ℝ f)
    (hx : x ≤ R) (hGrad : ∀ y ∈ Icc (0:ℝ) R, α ≤ deriv f y)
    (hB : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (d V : Ω → ℝ)
    (hd : Integrable d P) (hV : Integrable V P)
    (hFund : ∀ ω, 0 ≤ d ω ∧ d ω ≤ max 0 x)
    (hcash : (∫ ω,α*V ω ∂P) ≤ ∫ ω,f (x-d ω) ∂P) :
    α*(∫ ω, V ω+d ω ∂P) ≤ f x := by
  let G (ω : Ω) := f (x-d ω)
  have hG : Integrable G P :=
    Integrable.of_mem_Icc _ _ (hf.continuous.measurable.comp_aemeasurable
      (aemeasurable_const.sub hd.aemeasurable)) (Eventually.of_forall (fun ω => hB _))
  have hPoint (ω : Ω) : G ω+α*d ω ≤ f x :=
    Renaud2019.Parisian.Bridges.initialDividendFundedGradient f x (d ω) R α hf hx (hFund ω).1
      (hFund ω).2 hGrad
  have H := integral_mono (hG.add (hd.const_mul α)) (integrable_const (f x)) hPoint
  change (∫ ω,G ω + α*d ω ∂P) ≤ ∫ ω,f x ∂P at H
  rw [integral_add hG (hd.const_mul α),integral_const_mul] at H
  simp only [integral_const,probReal_univ,one_smul] at H
  rw [integral_add hV hd]
  rw [integral_const_mul] at hcash
  change (∫ ω, G ω ∂P)+α*(∫ ω,d ω ∂P) ≤ f x at H
  linarith
