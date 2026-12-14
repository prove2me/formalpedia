-- Prove2me | solution 1 for NAGFlow.GradCorr.eq_94
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:58:53.279734+00:00
-- url     : https://prove2.me/submissions/ae9cb39b-30b2-487b-9230-fe8755df5e3c

import Mathlib
import Definitions.hex_fd.hex_0b.Def_NAGFlow_GradCorr_Setting

private lemma quadratic_upper_bound {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {f : V → ℝ} {gradf : V → V} {μ L : ℝ}
    (hf : NAGFlow.PredCorr.IsS11 f gradf μ L) (y d : V) :
    f (y + d) - f y ≤ inner ℝ (gradf y) d + L / 2 * ‖d‖ ^ 2 := by
  let φ : ℝ → ℝ := fun t =>
    f (y + t • d) - t * inner ℝ (gradf y) d - L / 2 * ‖d‖ ^ 2 * t ^ 2
  have hφ (t : ℝ) : HasDerivAt φ
      (inner ℝ (gradf (y + t • d)) d - inner ℝ (gradf y) d -
        L / 2 * ‖d‖ ^ 2 * (2 * t)) t := by
    have hp : HasDerivAt (fun s : ℝ => y + s • d) d t := by
      simpa using ((hasDerivAt_id' t).smul_const d).const_add y
    have hline : HasDerivAt (fun s : ℝ => f (y + s • d))
        (inner ℝ (gradf (y + t • d)) d) t := by
      have hc := (hf.hasGrad (y + t • d)).hasFDerivAt.comp_hasDerivAt_of_eq t hp rfl
      exact hc
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    exact (hline.fun_sub (hasDerivAt_mul_const _)).fun_sub (hsq.const_mul _)
  have hanti : AntitoneOn φ (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t _ => (hφ t).continuousAt.continuousWithinAt)
      (fun t _ => (hφ t).differentiableAt.differentiableWithinAt)
    intro t ht
    have ht0 : 0 ≤ t := (interior_subset ht).1
    rw [(hφ t).deriv, sub_nonpos, ← inner_sub_left]
    calc
      _ ≤ ‖gradf (y + t • d) - gradf y‖ * ‖d‖ := real_inner_le_norm _ _
      _ ≤ L * ‖y + t • d - y‖ * ‖d‖ :=
        mul_le_mul_of_nonneg_right (hf.grad_lip _ _) (norm_nonneg _)
      _ = _ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
        ring
  have h := hanti (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  simp [φ] at h
  linarith only [h]

theorem solution {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (f : V → ℝ) (gradf : V → V) (μ L : ℝ) (hf : NAGFlow.PredCorr.IsS11 f gradf μ L)
    (y x' : V) (hx' : x' - y = -(1 / L) • gradf y) :
    f x' - f y ≤ -(1 / (2 * L)) * ‖gradf y‖ ^ 2 := by
  have h := quadratic_upper_bound hf y (x' - y)
  rw [add_sub_cancel, hx', real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (one_div_pos.mpr hf.L_pos)] at h
  refine h.trans_eq ?_
  have hL := hf.L_pos
  field_simp
  ring
