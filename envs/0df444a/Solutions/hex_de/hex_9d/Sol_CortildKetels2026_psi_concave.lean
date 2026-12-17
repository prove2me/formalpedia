-- Prove2me | solution 1 for CortildKetels2026.psi_concave
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T08:51:28.614485+00:00
-- url     : https://prove2.me/submissions/32d249e8-a6c3-4394-a4f2-f30bd1ecc93d

import Definitions.hex_c6.hex_75.Def_CortildKetels2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

open scoped InnerProductSpace RealInnerProductSpace Gradient
open CortildKetels2026

namespace CortildKetels2026

theorem line_hasDerivAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (hf : Differentiable ℝ f) (x d : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • d)) ⟪∇ f (x + t • d), d⟫ t := by
  have hg : HasGradientAt f (∇ f (x + t • d)) (x + t • d) := (hf _).hasGradientAt
  have hF := (hasGradientAt_iff_hasFDerivAt.1 hg)
  have hl : HasDerivAt (fun s : ℝ => x + s • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add x
  have := hF.comp_hasDerivAt t hl
  exact this

theorem psi_concave_arch {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (L : ℝ) (hf : LSmooth L f) (x : E) :
    ConcaveOn ℝ Set.univ fun s : ℝ => f (x - s • ∇ f x) - L * s ^ 2 / 2 * ‖∇ f x‖ ^ 2 := by
  set v := ∇ f x with hv
  have hfun : (fun s : ℝ => f (x - s • v) - L * s ^ 2 / 2 * ‖v‖ ^ 2)
      = fun s : ℝ => f (x - s • v) - L / 2 * ‖v‖ ^ 2 * s ^ 2 := by
    funext s; ring
  rw [hfun]
  have hφd : ∀ t, HasDerivAt (fun s : ℝ => f (x - s • v) - L / 2 * ‖v‖ ^ 2 * s ^ 2)
      (⟪∇ f (x + t • (-v)), -v⟫ - L * t * ‖v‖ ^ 2) t := by
    intro t
    have h1 := line_hasDerivAt f hf.1 x (-v) t
    have h2 : HasDerivAt (fun t : ℝ => L / 2 * ‖v‖ ^ 2 * t ^ 2) (L * t * ‖v‖ ^ 2) t :=
      ((hasDerivAt_pow 2 t).const_mul (L / 2 * ‖v‖ ^ 2)).congr_deriv (by push_cast; ring)
    have := h1.sub h2
    simp only [smul_neg, ← sub_eq_add_neg] at this ⊢
    exact this
  apply AntitoneOn.concaveOn_of_deriv convex_univ
  · exact fun t _ => (hφd t).continuousAt.continuousWithinAt
  · exact fun t _ => (hφd t).differentiableAt.differentiableWithinAt
  · intro s _ t _ hst
    simp only [(hφd s).deriv, (hφd t).deriv]
    have hlip := hf.2 (x + s • (-v)) (x + t • (-v))
    have hcs := real_inner_le_norm (∇ f (x + s • (-v)) - ∇ f (x + t • (-v))) v
    rw [inner_sub_left] at hcs
    have hn : ‖x + s • (-v) - (x + t • (-v))‖ = (t - s) * ‖v‖ := by
      rw [show x + s • (-v) - (x + t • (-v)) = (t - s) • v by
        simp only [smul_neg, sub_smul]; abel]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    rw [hn] at hlip
    have := mul_le_mul_of_nonneg_right hlip (norm_nonneg v)
    simp only [inner_neg_right]
    nlinarith

end CortildKetels2026

open scoped InnerProductSpace RealInnerProductSpace Gradient

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open CortildKetels2026 in
theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (L : ℝ) (hf : LSmooth L f) (x : E) :
    ConcaveOn ℝ Set.univ fun s : ℝ => f (x - s • ∇ f x) - L * s ^ 2 / 2 * ‖∇ f x‖ ^ 2 := by
  apply CortildKetels2026.psi_concave_arch <;> assumption
