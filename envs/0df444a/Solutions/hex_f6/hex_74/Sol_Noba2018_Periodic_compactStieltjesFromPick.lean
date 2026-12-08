-- Prove2me | solution 1 for Noba2018.Periodic.compactStieltjesFromPick
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:44:38.22365+00:00
-- url     : https://prove2.me/submissions/5dd3fdc4-b552-4b8e-b0ce-906be1b0e9a6

import Theorems.hex_0a.hex_49.Thm_OAI_EntropyPhotonNumber_Herglotz_compact_stieltjes_representation
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

open MeasureTheory Set Filter OAI.EntropyPhotonNumber.Herglotz
noncomputable section
set_option autoImplicit false

/-- The proved compact boundary Stieltjes theorem, expressed using a finite
real measure and clipped coordinate so downstream supports need no angle APIs. -/
theorem solution (R : ℂ → ℂ)
    (hR : AnalyticOnNhd ℂ R {z | 0 < z.im})
    (hn : ∀ z : ℂ, 0 < z.im → (R z).im ≤ 0)
    (hp : ∀ x : ℝ, 0 < x → AnalyticAt ℂ R (x:ℂ) ∧ (R (x:ℂ)).im = 0 ∧ 0 ≤ (R (x:ℂ)).re) :
    ∃ (c : ℝ) (ν : Measure ℝ) (u : ℝ → ℝ), 0 ≤ c ∧ IsFiniteMeasure ν ∧ Measurable u ∧
      (∀ a, u a ∈ Icc (0:ℝ) 1) ∧
      (∀ x > 0, Integrable (fun a => (1+(x-1)*u a)⁻¹) ν) ∧
      ∀ x : ℝ, 0 < x → (R (x:ℂ)).re = c+∫ a, (1+(x-1)*u a)⁻¹ ∂ν := by
  obtain ⟨c,hc,γ,hγ⟩ := compact_stieltjes_representation hR hn hp
  let ν := (γ : Measure _).map boundaryParameter
  let u (a : ℝ) := max 0 (min 1 a)
  haveI : IsFiniteMeasure ν := (γ : Measure _).isFiniteMeasure_map boundaryParameter
  have hu : Continuous u := by unfold u; fun_prop
  have hI : ∀ a, u a ∈ Icc (0:ℝ) 1 := fun a => ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  have hK (x : ℝ) (hx : 0 < x) : Integrable (fun a => (1+(x-1)*u a)⁻¹) ν := by
    have hi : Continuous (fun a => (1+(x-1)*u a)⁻¹) := by
      refine Continuous.inv₀ (by fun_prop) fun a => (real_compactDen_pos (hI a) hx).ne'
    apply (integrable_const ((min 1 x)⁻¹) (μ := ν)).mono' hi.aestronglyMeasurable
    exact Eventually.of_forall fun a => by
      have hp₁ := real_compactDen_pos (hI a) hx
      have hp₂ : 0 < min 1 x := lt_min zero_lt_one hx
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hp₁.le), inv_le_inv₀ hp₁ hp₂]
      by_cases hh : x ≤ 1
      · rw [min_eq_right hh]
        nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr (hI a).2)]
      · rw [min_eq_left (le_of_not_ge hh)]
        exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (le_of_not_ge hh)) (hI a).1)
  refine ⟨c,ν,u,hc,inferInstance,hu.measurable,hI,hK,?_⟩
  intro x hx
  rw [hγ x hx]
  congr 1
  rw [integral_map continuous_boundaryParameter.measurable.aemeasurable (hK x hx).aestronglyMeasurable]
  congr 1
  funext θ
  have hh := boundaryParameter_mem θ
  simp [u,min_eq_right hh.2,max_eq_right hh.1]

