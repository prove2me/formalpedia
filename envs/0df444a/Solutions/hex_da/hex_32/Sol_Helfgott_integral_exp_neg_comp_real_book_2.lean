-- Prove2me | solution 2 for Helfgott.integral_exp_neg_comp_real_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T11:12:27.277649+00:00
-- url     : https://prove2.me/submissions/ff85e130-93db-4cbe-8f88-ee555eb7ee43

import Mathlib
open Complex MeasureTheory Set Filter
open scoped Real

theorem solution (g : ℝ → ℝ) :
    ∫ u : ℝ, Real.exp (-u) * g (Real.exp (-u)) = ∫ v in Set.Ioi (0 : ℝ), g v := by
  have hderiv : ∀ x ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt (fun u : ℝ => Real.exp (-u)) (-(Real.exp (-x))) Set.univ x := by
    intro x _
    have h3 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-(Real.exp (-x))) x := by
      simpa using (hasDerivAt_neg x).exp
    exact h3.hasDerivWithinAt
  have hinj : Set.InjOn (fun u : ℝ => Real.exp (-u)) Set.univ := by
    intro a _ b _ hab
    have h : Real.exp (-a) = Real.exp (-b) := hab
    have := Real.exp_injective h
    linarith
  have hrange : Set.range (fun u : ℝ => Real.exp (-u)) = Set.Ioi (0 : ℝ) := by
    ext v
    constructor
    · rintro ⟨u, rfl⟩; exact Real.exp_pos _
    · intro hv
      obtain ⟨w, hw⟩ := show v ∈ Set.range Real.exp from by rw [Real.range_exp]; exact hv
      exact ⟨-w, by simp [hw]⟩
  have h := integral_image_eq_integral_abs_deriv_smul (f := fun u : ℝ => Real.exp (-u))
    (f' := fun u : ℝ => -(Real.exp (-u))) (s := Set.univ) MeasurableSet.univ hderiv hinj g
  rw [Set.image_univ, hrange] at h
  simpa [abs_neg, abs_of_pos (Real.exp_pos _)] using h.symm
