-- Prove2me | solution 1 for RefractedLevy2010.Bridges.farUpperKernelBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:01:17.268108+00:00
-- url     : https://prove2.me/submissions/f8508d03-c7a3-4328-8e46-13ac212d3b5c

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_cc.hex_90.Thm_RefractedLevy2010_Bridges_farUpperConvolutionBound
import Theorems.hex_c5.hex_25.Thm_RefractedLevy2010_Bridges_shiftedDerivativeTailUniform

open MeasureTheory Set Filter RefractedLevy2010
open scoped Topology Classical
noncomputable section

theorem solution (W V : ℝ → ℝ) (δ b p r a : ℝ) (hδ : 0 ≤ δ) (hb : 0 ≤ b) (hba : b ≤ a)
    (hp : 0 ≤ p) (hr : 0 ≤ r) (hWa : 0 < W a) (hVa : 0 < V a)
    (hW : Monotone W) (hVm : Measurable V) (hVn : ∀ x, 0 ≤ V x)
    (hI : IntegrableOn (fun z => Real.exp (-r*z)*deriv W z) (Ioi 0))
    (hWR : ∀ z ≥ 0, W (a-z)/W a ≤ Real.exp (-p*z))
    (hVR : ∀ z ≥ 0, V (a-z)/V a ≤ Real.exp (-r*z))
    (hR : W a/V a ≤ 1) :
    ∀ y ≥ 0, kernel W V δ b a y/V a ≤ 1+δ*tailLaplace (deriv W) r 0 := by
  have hd : 0 ≤ tailLaplace (deriv W) r 0 :=
    integral_nonneg (fun _ => mul_nonneg (Real.exp_pos _).le hW.deriv_nonneg)
  intro y hy
  by_cases hby : b ≤ y
  · rw [kernel,if_pos hby]
    have h : Real.exp (-r*y) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) hy)
    exact ((hVR y hy).trans h).trans (le_add_of_nonneg_right (mul_nonneg hδ hd))
  · rw [kernel,if_neg hby,w,add_div,mul_div_assoc]
    have h : Real.exp (-p*y) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) hy)
    have hW' : W (a-y)/V a ≤ 1 := by
      have he : W (a-y)/V a = (W (a-y)/W a)*(W a/V a) := by field_simp [hWa.ne']
      rw [he]
      exact (mul_le_mul_of_nonneg_right ((hWR y hy).trans h) (div_nonneg hWa.le hVa.le)).trans
        (by simpa only [one_mul] using hR)
    obtain ⟨hi,ht⟩ := Bridges.shiftedDerivativeTailUniform W r b y hr hy (le_of_not_ge hby) hW hI
    have hQ := Bridges.farUpperConvolutionBound V (fun z => deriv W (z-y)) r b a hba hb hVm
      ((measurable_deriv W).comp (measurable_id.sub_const y)) hVn hVa
      (fun _ _ => hW.deriv_nonneg) hVR hi
    exact add_le_add hW' (mul_le_mul_of_nonneg_left (hQ.trans ht) hδ)
