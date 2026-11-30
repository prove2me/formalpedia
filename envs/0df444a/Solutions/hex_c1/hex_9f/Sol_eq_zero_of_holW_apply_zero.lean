-- Prove2me | solution 1 for eq_zero_of_holW_apply_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:57:52.016353+00:00
-- url     : https://prove2.me/submissions/17953f94-aad3-4903-8b72-25743a95c945

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_9e.hex_e4.Thm_holW_spec
public import Theorems.hex_27.hex_56.Thm_circ_mem_ball
public import Theorems.hex_3b.hex_d4.Thm_coefAng_apply_zero
public import Theorems.hex_e8.hex_a8.Thm_coefAng_apply_succ
public import Theorems.hex_2c.hex_96.Thm_dAng_ne_zero

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1))
    (hinj : InjOn G (ball 0 1)) (hk : k ≠ 0) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (z : L2N)
    (h0 : ∀ θ ∈ Icc 0 (2 * π), holW G k r θ z 0 = 0) : z = 0 := by
  have hr' := Ioo_subset_Ico_self hr
  obtain ⟨hW0, hW⟩ := holW_spec k isOpen_ball hG (circ_mem_ball hr')
  set f : ℝ → L2N := fun θ => holW G k r θ z with hf
  have hfd : ∀ θ ∈ Icc 0 (2 * π), ∀ n : ℕ, HasDerivWithinAt (fun t => f t n)
      (coefAng G k r θ (f θ) n) (Icc 0 (2 * π)) θ := by
    intro θ hθ n
    let L : (L2N →L[ℂ] L2N) →L[ℝ] ℂ :=
      ((coordCLM n).comp (ContinuousLinearMap.apply ℂ L2N z)).restrictScalars ℝ
    have h2 := L.hasFDerivAt.comp_hasDerivWithinAt θ (hW θ hθ)
    simpa [Function.comp_def, hf, L] using h2
  have huniq : ∀ θ ∈ Icc 0 (2 * π), ∀ n : ℕ, (∀ t ∈ Icc 0 (2 * π), f t n = 0) →
      coefAng G k r θ (f θ) n = 0 := by
    intro θ hθ n hzero
    have hc : HasDerivWithinAt (fun t => f t n) 0 (Icc 0 (2 * π)) θ :=
      (hasDerivWithinAt_const θ _ (0 : ℂ)).congr (fun t ht => hzero t ht) (hzero θ hθ)
    exact (uniqueDiffOn_Icc (by positivity) θ hθ).eq_deriv _ (hfd θ hθ n) hc
  have hfac : ∀ θ, -(I * k / 2) * dAng G r θ ≠ 0 := fun θ =>
    mul_ne_zero (neg_ne_zero.2 (div_ne_zero (mul_ne_zero I_ne_zero (ofReal_ne_zero.2 hk))
      two_ne_zero)) (dAng_ne_zero hG hinj hr θ)
  have key : ∀ n : ℕ, ∀ θ ∈ Icc 0 (2 * π), f θ n = 0 ∧ f θ (n + 1) = 0 := by
    intro n
    induction n with
    | zero =>
      intro θ hθ
      refine ⟨h0 θ hθ, ?_⟩
      have := huniq θ hθ 0 h0
      rw [coefAng_apply_zero] at this
      exact (mul_eq_zero.1 this).resolve_left (hfac θ)
    | succ n ih =>
      intro θ hθ
      refine ⟨(ih θ hθ).2, ?_⟩
      have := huniq θ hθ (n + 1) (fun t ht => (ih t ht).2)
      rw [coefAng_apply_succ, (ih θ hθ).1, mul_zero, add_zero, ← mul_assoc] at this
      exact (mul_eq_zero.1 this).resolve_left (hfac θ)
  have hz : f 0 = z := by simp [hf, hW0]
  ext n
  rw [← hz]
  exact (key n 0 ⟨le_rfl, by positivity⟩).1
