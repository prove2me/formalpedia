-- Prove2me | solution 1 for RefractedLevy2010.Bridges.farUpperRefractedKernel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:10:16.719975+00:00
-- url     : https://prove2.me/submissions/4f768e06-4212-42fc-af72-e1c10afa2d45

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_bc.hex_da.Thm_RefractedLevy2010_Bridges_farUpperConvolutionRatio
import Theorems.hex_8b.hex_8d.Thm_RefractedLevy2010_Bridges_tiltedScaleRatios
import Theorems.hex_7c.hex_2b.Thm_RefractedLevy2010_Bridges_differentRootScaleQuotient

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem solution (W V : ℝ → ℝ) (δ b p r L M : ℝ) (hb : 0 ≤ b) (hpr : p < r)
    (hL : 0 < L) (hM : 0 < M)
    (hWm : Monotone W) (hVm : Measurable V) (hV0 : ∀ x < 0, V x = 0)
    (hVn : ∀ x, 0 ≤ V x) (hVpos : ∀ x > 0, 0 < V x)
    (hWpos : ∀ x > 0, 0 < W x)
    (hTW : Tendsto (fun x : ℝ => Real.exp (-p*x)*W x) atTop (𝓝 L))
    (hTV : Tendsto (fun x : ℝ => Real.exp (-r*x)*V x) atTop (𝓝 M))
    (hMW : Monotone (fun x : ℝ => Real.exp (-p*x)*W x))
    (hMV : Monotone (fun x : ℝ => Real.exp (-r*x)*V x))
    (hI : ∀ y ≤ b, IntegrableOn
      (fun z => Real.exp (-r*z)*deriv W (z-y)) (Ioi b)) :
    (∀ y ≤ b, Tendsto (fun a : ℝ => w W V δ b a y/V a) atTop
      (𝓝 (δ*tailLaplace (fun z => deriv W (z-y)) r b))) ∧
    (∀ y, Tendsto (fun a : ℝ => kernel W V δ b a y/V a) atTop
      (𝓝 (if b ≤ y then Real.exp (-r*y) else δ*tailLaplace (fun z => deriv W (z-y)) r b))) := by
  obtain ⟨hRW,_⟩ := Bridges.tiltedScaleRatios W p L hL hTW hMW
  obtain ⟨hRV,hBV⟩ := Bridges.tiltedScaleRatios V r M hM hTV hMV
  have hQ := Bridges.differentRootScaleQuotient W V p r L M hpr hM hTW hTV
  have hw (y : ℝ) (hy : y ≤ b) : Tendsto (fun a : ℝ => w W V δ b a y/V a) atTop
      (𝓝 (δ*tailLaplace (fun z => deriv W (z-y)) r b)) := by
    have hT₁ : Tendsto (fun a : ℝ => W (a-y)/V a) atTop (𝓝 0) := by
      have hl := (hRW y).mul hQ
      simp only [mul_zero] at hl
      refine hl.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
      change W (a-y)/W a*(W a/V a) = W (a-y)/V a
      field_simp [(hWpos a ha).ne']
    have hT₂ := Bridges.farUpperConvolutionRatio V (fun z => deriv W (z-y)) r b hb hVm
      ((measurable_deriv W).comp (measurable_id.sub_const y)) hV0 hVn hVpos
      (fun z _ => hWm.deriv_nonneg) hRV hBV (hI y hy)
    simpa only [w,add_div,mul_div_assoc,zero_add,tailLaplace] using hT₁.add (hT₂.const_mul δ)
  refine ⟨hw,?_⟩
  intro y
  by_cases hy : b ≤ y
  · simpa only [kernel,if_pos hy] using hRV y
  · simpa only [kernel,if_neg hy] using hw y (le_of_not_ge hy)
