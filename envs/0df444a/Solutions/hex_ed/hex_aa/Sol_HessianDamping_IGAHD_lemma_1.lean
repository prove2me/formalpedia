-- Prove2me | solution 1 for HessianDamping.IGAHD.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T03:52:35.989784+00:00
-- url     : https://prove2.me/submissions/a4415529-66e5-49d2-af19-45bc78673340

import Mathlib
import Definitions.hex_36.hex_73.Def_HessianDamping_IGAHD_Setting

private theorem hasDerivAt_alongLine {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} (hf : Differentiable ℝ f)
    (x d : H) (t : ℝ) :
    HasDerivAt (fun r : ℝ => f (x + r • d)) (inner ℝ (gradient f (x + t • d)) d) t := by
  have hline : HasDerivAt (fun r : ℝ => x + r • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add x
  simpa only [InnerProductSpace.toDual_apply_apply, Function.comp_def] using
    (hf (x + t • d)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline

/-- The upper quadratic bound obtained by restricting to the line in direction `d`. -/
private theorem smooth_upper {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} (hf : Differentiable ℝ f)
    {L : ℝ} (hLip : ∀ u v : H, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖)
    (x d : H) : f (x + d) ≤ f x + inner ℝ (gradient f x) d + L / 2 * ‖d‖ ^ 2 := by
  let a := inner ℝ (gradient f x) d
  let b := L / 2 * ‖d‖ ^ 2
  let g := fun t : ℝ => f (x + t • d) - a * t - b * t ^ 2
  have hg (t : ℝ) : HasDerivAt g
      (inner ℝ (gradient f (x + t • d)) d - a - b * (2 * t)) t := by
    have hlinear : HasDerivAt (fun r : ℝ => a * r) a t := hasDerivAt_const_mul a
    have hquadratic : HasDerivAt (fun r : ℝ => b * r ^ 2) (b * (2 * t)) t := by
      simpa using ((hasDerivAt_id' t).fun_pow 2).const_mul b
    exact ((hasDerivAt_alongLine hf x d t).fun_sub hlinear).fun_sub hquadratic
  have hg_diff : Differentiable ℝ g := fun t => (hg t).differentiableAt
  have hanti : AntitoneOn g (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hg_diff.continuous.continuousOn
      hg_diff.differentiableOn
    intro t ht
    have ht0 : 0 ≤ t := by
      rw [interior_Icc] at ht
      exact ht.1.le
    rw [(hg t).deriv]
    have hgrad : ‖gradient f (x + t • d) - gradient f x‖ ≤ L * (t * ‖d‖) := by
      simpa only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0] using
        hLip (x + t • d) x
    have hinner : inner ℝ (gradient f (x + t • d)) d - a ≤ L * (t * ‖d‖) * ‖d‖ := by
      rw [show a = inner ℝ (gradient f x) d from rfl, ← inner_sub_left]
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hgrad (norm_nonneg _))
    dsimp [b]
    linarith only [hinner]
  have hend := hanti (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  simp only [g, a, b, zero_smul, add_zero, mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero,
    one_smul, one_pow, mul_one] at hend
  linarith only [hend]

/-- The tangent affine function supports a differentiable convex function. -/
private theorem convex_support {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hf : Differentiable ℝ f) (x z : H) :
    f x + inner ℝ (gradient f x) (z - x) ≤ f z := by
  let p := AffineMap.lineMap (k := ℝ) x z
  have hconv_line : ConvexOn ℝ Set.univ (f ∘ p) := by
    simpa using hconv.comp_affineMap p
  have hderiv : HasDerivAt (f ∘ p) (inner ℝ (gradient f x) (z - x)) 0 := by
    simpa [p, Function.comp_def, AffineMap.lineMap_apply_module', add_comm] using
      hasDerivAt_alongLine hf x (z - x) 0
  have h := hconv_line.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1)
    zero_lt_one hderiv
  simp only [slope_def_field, Function.comp_apply, p, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one, sub_zero, div_one] at h
  linarith only [h]

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → ℝ) (hfconv : ConvexOn ℝ Set.univ f) (hfdiff : Differentiable ℝ f)
    (L : ℝ) (hL : 0 < L)
    (hLip : ∀ u v : H, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖)
    (s : ℝ) (hs : 0 < s) (hsL : s ≤ 1 / L) :
    ∀ u v : H, f (v - s • gradient f v) ≤
      f u + inner ℝ (gradient f v) (v - u)
        - s / 2 * ‖gradient f v‖ ^ 2
        - s / 2 * ‖gradient f u - gradient f v‖ ^ 2 := by
  have hstep (x d : H) : f (x - s • d) ≤
      f x - s * inner ℝ (gradient f x) d + s / 2 * ‖d‖ ^ 2 := by
    have hLs : s * L ≤ 1 := (le_div_iff₀ hL).mp hsL
    have hquad : L / 2 * (s * ‖d‖) ^ 2 ≤ s / 2 * ‖d‖ ^ 2 := by
      calc
        L / 2 * (s * ‖d‖) ^ 2 = (s * L) * (s / 2 * ‖d‖ ^ 2) := by ring
        _ ≤ 1 * (s / 2 * ‖d‖ ^ 2) := mul_le_mul_of_nonneg_right hLs (by positivity)
        _ = s / 2 * ‖d‖ ^ 2 := by rw [one_mul]
    have h := smooth_upper hfdiff hLip x (-(s • d))
    simp only [← sub_eq_add_neg, inner_neg_right, real_inner_smul_right, norm_neg,
      norm_smul, Real.norm_eq_abs, abs_of_pos hs] at h
    linarith only [h, hquad]
  intro u v
  let d := gradient f u - gradient f v
  let z := u - s • d
  have hlower := convex_support hfconv hfdiff v z
  have hupper := hstep u d
  have hshift : z - v = -(v - u) - s • d := by
    dsimp [z]
    abel
  rw [hshift, inner_sub_right, inner_neg_right, real_inner_smul_right] at hlower
  have hsquare : inner ℝ (gradient f u) d - inner ℝ (gradient f v) d = ‖d‖ ^ 2 := by
    rw [← inner_sub_left]
    exact real_inner_self_eq_norm_sq d
  have hremainder : f v ≤ f u + inner ℝ (gradient f v) (v - u) - s / 2 * ‖d‖ ^ 2 := by
    change f z ≤ _ at hupper
    linarith only [hlower, hupper, congrArg (fun a : ℝ => s * a) hsquare]
  have hdescent := hstep v (gradient f v)
  rw [real_inner_self_eq_norm_sq] at hdescent
  change f (v - s • gradient f v) ≤ _ - s / 2 * ‖d‖ ^ 2
  linarith only [hdescent, hremainder]
