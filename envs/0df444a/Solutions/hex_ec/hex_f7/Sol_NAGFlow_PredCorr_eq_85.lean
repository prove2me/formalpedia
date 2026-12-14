-- Prove2me | solution 1 for NAGFlow.PredCorr.eq_85
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:31:36.197666+00:00
-- url     : https://prove2.me/submissions/8be35994-8e8c-4247-9e55-d74664f2de62

import Mathlib
import Definitions.hex_c9.hex_c4.Def_NAGFlow_PredCorr_Setting

open NAGFlow.PredCorr

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

private lemma smoothUpper {f : V → ℝ} {gradf : V → V} {μ L : ℝ}
    (hf : IsS11 f gradf μ L) (y z : V) :
    f z ≤ f y + inner ℝ (gradf y) (z - y) + L / 2 * ‖z - y‖ ^ 2 := by
  let d := z - y
  let F := fun t : ℝ => f (y + t • d) - t ^ 2 * (L / 2 * ‖d‖ ^ 2)
  let F' := fun t : ℝ => inner ℝ (gradf (y + t • d)) d - 2 * t * (L / 2 * ‖d‖ ^ 2)
  have hF (t : ℝ) : HasDerivAt F (F' t) t := by
    have hline : HasDerivAt (fun r : ℝ => y + r • d) d t := by
      simpa using ((hasDerivAt_id' t).smul_const d).const_add y
    have hcomp : HasDerivAt (fun r : ℝ => f (y + r • d))
        (inner ℝ (gradf (y + t • d)) d) t :=
      (hf.hasGrad _).hasFDerivAt.comp_hasDerivAt t hline
    have hquad : HasDerivAt (fun r : ℝ => r ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_id' t).fun_pow 2
    exact hcomp.sub (hquad.mul_const _)
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope F F' zero_lt_one
    (fun u _ => (hF u).continuousAt.continuousWithinAt) (fun u _ => hF u)
  have hbound := (real_inner_le_norm (gradf (y + t • d) - gradf y) d).trans
    (mul_le_mul_of_nonneg_right (hf.grad_lip _ _) (norm_nonneg d))
  rw [inner_sub_left, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos ht.1] at hbound
  have hend : y + (1 : ℝ) • d = z := by simp [d]
  simp only [F, F', hend, zero_smul, add_zero, one_pow, one_mul, zero_pow (by decide : 2 ≠ 0),
    zero_mul, sub_zero, div_one] at he
  change f z ≤ f y + inner ℝ (gradf y) d + L / 2 * ‖d‖ ^ 2
  linarith only [he, hbound]

private lemma gammaStep {μ : ℝ} {α γ : ℕ → ℝ} (hγ : IsGammaRun μ α γ) (k : ℕ) :
    (1 + α k) * γ (k + 1) = γ k + α k * μ := by
  have h := (div_eq_iff (hγ.alpha_pos k).ne').mp (hγ.gamma_eq k)
  linarith

private lemma gammaPos {μ : ℝ} {α γ : ℕ → ℝ} (hμ : 0 ≤ μ)
    (hγ : IsGammaRun μ α γ) (k : ℕ) : 0 < γ k := by
  induction k with
  | zero => exact hγ.gamma0_pos
  | succ k ih =>
    have ha := hγ.alpha_pos k
    have h : 0 < (1 + α k) * γ (k + 1) := by rw [gammaStep hγ k]; positivity
    exact pos_of_mul_pos_right h (by positivity)

omit [CompleteSpace V] in
private lemma threePoint (w v s : V) :
    2 * inner ℝ (w - v) (w - s) = ‖w - v‖ ^ 2 + ‖w - s‖ ^ 2 - ‖v - s‖ ^ 2 := by
  have h := norm_sub_sq_real (w - v) (w - s)
  rw [sub_sub_sub_cancel_left, norm_sub_rev s v] at h
  linarith

omit [CompleteSpace V] in
private lemma kineticBound {a g μ : ℝ} (ha : 0 < a) (hg : 0 < g) (hμ : 0 ≤ μ)
    (y v w s p : V)
    (hv : (1 / a) • (w - v) = (μ / g) • (y - w) - (1 / g) • p) :
    a * inner ℝ p (w - s) + (g + a * μ) / 2 * ‖w - s‖ ^ 2 ≤
      g / 2 * (‖v - s‖ ^ 2 - ‖w - v‖ ^ 2) + a * μ / 2 * ‖s - y‖ ^ 2 := by
  have h := congrArg (fun u : V => inner ℝ u (w - s)) hv
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    ← neg_sub w y, inner_neg_left] at h
  field_simp at h
  rw [norm_sub_rev s y]
  have hy : 0 ≤ a * μ * ‖w - y‖ ^ 2 := by positivity
  linarith only [h, hy, congrArg (fun r : ℝ => g * r) (threePoint w v s),
    congrArg (fun r : ℝ => a * μ * r) (threePoint w y s)]

omit [CompleteSpace V] in
private lemma unscale {a : ℝ} (ha : 0 < a) {u v : V} (h : (1 / a) • u = v) :
    u = a • v := by
  rw [← h, one_div, smul_inv_smul₀ ha.ne']

omit [CompleteSpace V] in
private lemma correction {a : ℝ} (ha : 0 < a) (x y z v w : V)
    (hy : y - x = a • (v - y)) (hz : z - x = a • (w - z)) :
    ‖z - y‖ ^ 2 = (a / (1 + a)) ^ 2 * ‖w - v‖ ^ 2 := by
  have h : (1 + a) • (z - y) = a • (w - v) := by
    calc
      _ = (z - x) - (y - x) + a • (z - y) := by module
      _ = _ := by rw [hy, hz]; module
  have hd : z - y = (a / (1 + a)) • (w - v) := by
    rw [div_eq_inv_mul, ← smul_smul, ← h, inv_smul_smul₀ (by positivity : 1 + a ≠ 0)]
  rw [hd, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

omit [CompleteSpace V] in
private lemma linearPart {a : ℝ} (x y z w s p : V) (hz : z - x = a • (w - z)) :
    (1 + a) * inner ℝ p (z - y) =
      inner ℝ p (x - y) + a * inner ℝ p (s - y) + a * inner ℝ p (w - s) := by
  have h : (1 + a) • (z - y) = (x - y) + a • (s - y) + a • (w - s) := by
    calc
      _ = (z - x) + (x - y) + a • (z - y) := by module
      _ = _ := by rw [hz]; module
  rw [← real_inner_smul_right, h, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right]

private lemma stepBound {f : V → ℝ} {gradf : V → V} {μ L a g b : ℝ}
    (hf : IsS11 f gradf μ L) (ha : 0 < a) (hg : 0 < g) (hb : (1 + a) * b = g + a * μ)
    (x y z v w s : V)
    (hy : (1 / a) • (y - x) = v - y)
    (hv : (1 / a) • (w - v) = (μ / g) • (y - w) - (1 / g) • gradf y)
    (hz : (1 / a) • (z - x) = w - z) :
    (1 + a) * lyapPt f s z w b ≤ lyapPt f s x v g +
      ((1 + a) * (L / 2) * (a / (1 + a)) ^ 2 - g / 2) * ‖w - v‖ ^ 2 := by
  have hs := smoothUpper hf y z
  rw [correction ha x y z v w (unscale ha hy) (unscale ha hz)] at hs
  have hx : 0 ≤ f x - f y - inner ℝ (gradf y) (x - y) :=
    le_trans (mul_nonneg (div_nonneg hf.mu_nonneg (by norm_num)) (sq_nonneg _)) (hf.mu_convex x y)
  have hc := hf.mu_convex s y
  have hl := linearPart x y z w s (gradf y) (unscale ha hz)
  have hk := kineticBound ha hg hf.mu_nonneg y v w s (gradf y) hv
  unfold lyapPt
  linear_combination (1 + a) * hs + hx + a * hc + hl + hk + (‖w - s‖ ^ 2 / 2) * hb

end

theorem solution {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (f : V → ℝ) (gradf : V → V) (μ L : ℝ) (hf : IsS11 f gradf μ L)
    (xstar : V) (hxstar : ∀ y, f xstar ≤ f y)
    (α γ : ℕ → ℝ) (hγ : IsGammaRun μ α γ)
    (x y v : ℕ → V) (hrun : IsPCRun gradf μ α γ x y v) (k : ℕ) :
    lyap f xstar x v γ (k + 1) ≤
      lyap f xstar x v γ k / (1 + α k) +
        (L * α k ^ 2 / (2 * (1 + α k) ^ 2) - γ k / (2 * (1 + α k))) * ‖v (k + 1) - v k‖ ^ 2 := by
  have ha := hγ.alpha_pos k
  have h := stepBound hf ha (gammaPos hf.mu_nonneg hγ k) (gammaStep hγ k)
    (x k) (y k) (x (k + 1)) (v k) (v (k + 1)) xstar (hrun.y_eq k) (hrun.v_eq k) (hrun.x_eq k)
  apply (le_div_iff₀' (by positivity : 0 < 1 + α k) |>.mpr h).trans
  unfold lyap
  exact le_of_eq (by field_simp)
