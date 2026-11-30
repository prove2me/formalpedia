-- Prove2me | solution 1 for dirichletEigenvalue_le_homothety
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:21:34.127406+00:00
-- url     : https://prove2.me/submissions/4aa7ee58-c464-4087-bcb1-e24b96770cf3

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_67.hex_95.Thm_dirichletEigenvalue_le_of_biholomorphic

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Complex
theorem _root_.solution {Ω : Set ℂ} (hΩ : IsOpen Ω) (p : ℂ) {c : ℝ}
    (hc : 0 < c) (j : ℕ) :
    dirichletEigenvalue Ω j ≤
      ENNReal.ofReal (c ^ 2) * dirichletEigenvalue ((fun w => p + (c : ℂ) * (w - p)) '' Ω) j := by
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hd : ∀ z, HasDerivAt (fun w => p + (c : ℂ) * (w - p)) (c : ℂ) z := fun z => by
    simpa using ((hasDerivAt_id z).sub_const p).const_mul (c : ℂ) |>.const_add p
  refine dirichletEigenvalue_le_of_biholomorphic hΩ (Ψ := fun w => p + (c : ℂ)⁻¹ * (w - p))
    (fun z _ => (hd z).differentiableAt.differentiableWithinAt) ?_ rfl (by fun_prop) ?_ ?_
    (by positivity) ?_ j
  · intro x _ y _ h
    simpa [hcC, sub_eq_iff_eq_add] using h
  · rintro _ ⟨z, hz, rfl⟩
    simpa [hcC] using hz
  · rintro _ ⟨z, hz, rfl⟩
    simp [hcC]
  · intro z _
    rw [(hd z).deriv, Complex.norm_real, Real.norm_of_nonneg hc.le]
