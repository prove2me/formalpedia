-- Prove2me | solution 1 for MatchedUCLB.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:14:30.326332+00:00
-- url     : https://prove2.me/submissions/9a109b6b-a1ff-488e-b5f6-b8fbdcd0a4fc

import Mathlib
import Definitions.hex_bc.hex_29.Def_MatchedUCLB_smoothMax

open scoped ContDiff Topology
open MatchedUCLB

private noncomputable def bump (u : ℝ) : ℝ := expNegInvGlue (1 - u ^ 2)

private lemma bump_smooth : ContDiff ℝ ∞ bump := by
  unfold bump
  exact expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

private lemma mass_pos : 0 < ∫ u in (-1 : ℝ)..1, bump u := by
  refine intervalIntegral.integral_pos (by norm_num) bump_smooth.continuous.continuousOn
    (fun _ _ => expNegInvGlue.nonneg _) ⟨0, by norm_num, ?_⟩
  exact expNegInvGlue.pos_of_pos (by norm_num)

private lemma phi_eq (u : ℝ) :
    phi u = (∫ w in (-1 : ℝ)..1, bump w)⁻¹ * bump u := by
  have h (x : ℝ) :
      (if |x| < 1 then Real.exp (-1 / (1 - x ^ 2)) else 0) = bump x := by
    have hpos : 0 < 1 - x ^ 2 ↔ |x| < 1 := by rw [sub_pos, sq_lt_one_iff_abs_lt_one]
    simp only [bump, expNegInvGlue, ← not_lt, hpos, ite_not, neg_div, one_div]
  simp only [phi, h]

private lemma phi_smooth : ContDiff ℝ ∞ phi := by
  rw [show phi = fun u => (∫ w in (-1 : ℝ)..1, bump w)⁻¹ * bump u from funext phi_eq]
  exact contDiff_const.mul bump_smooth

private lemma phi_nonneg (u : ℝ) : 0 ≤ phi u := by
  rw [phi_eq]
  exact mul_nonneg (inv_nonneg.mpr mass_pos.le) (expNegInvGlue.nonneg _)

private lemma phi_zero {u : ℝ} (hu : ¬ |u| < 1) : phi u = 0 := by
  simp [phi, hu]

private lemma phi_mass : (∫ u in (-1 : ℝ)..1, phi u) = 1 := by
  simp_rw [phi_eq]
  rw [intervalIntegral.integral_const_mul, inv_mul_cancel₀ mass_pos.ne']

private lemma phi_moment : (∫ u in (-1 : ℝ)..1, u * phi u) = 0 := by
  have heven (u : ℝ) : phi (-u) = phi u := by simp [phi]
  have h := intervalIntegral.integral_comp_neg (a := -1) (b := 1) (fun u => u * phi u)
  simp only [heven, neg_mul, intervalIntegral.integral_neg, neg_neg] at h
  linarith

private lemma integral_affine (a b x : ℝ) :
    (∫ u in (-1 : ℝ)..x, (a - b * u) * phi u) =
      a * (∫ u in (-1 : ℝ)..x, phi u) - b * (∫ u in (-1 : ℝ)..x, u * phi u) := by
  have ha : Continuous (fun u => a * phi u) := continuous_const.mul phi_smooth.continuous
  have hb : Continuous (fun u => b * (u * phi u)) :=
    continuous_const.mul (continuous_id.mul phi_smooth.continuous)
  simp_rw [sub_mul, mul_assoc]
  rw [intervalIntegral.integral_sub (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private lemma primitive_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => ∫ u in (-1 : ℝ)..x, f u) := by
  have hd (x : ℝ) : HasDerivAt (fun y => ∫ u in (-1 : ℝ)..y, f u) (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable _ _)
      hf.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuous.continuousAt
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt, ?_⟩
  rw [show deriv (fun y => ∫ u in (-1 : ℝ)..y, f u) = f from funext fun x => (hd x).deriv]
  exact hf

private lemma psi_formula {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    psi δ t = t * (∫ u in (-1 : ℝ)..t / δ, phi u) -
      δ * (∫ u in (-1 : ℝ)..t / δ, u * phi u) := by
  let f := fun u : ℝ => max (t - δ * u) 0 * phi u
  have hf : Continuous f := by
    unfold f
    exact ((continuous_const.sub (continuous_const.mul continuous_id)).max continuous_const).mul
      phi_smooth.continuous
  change (∫ u in (-1 : ℝ)..1, f u) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (-1) (t / δ)) (hf.intervalIntegrable _ _), ← integral_affine]
  have hleft : (∫ u in (-1 : ℝ)..t / δ, f u) =
      ∫ u in (-1 : ℝ)..t / δ, (t - δ * u) * phi u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rcases Set.mem_uIcc.mp hu with hu | hu
    · have h : δ * u ≤ t := by simpa [mul_comm] using (le_div_iff₀ hδ).mp hu.2
      simp [f, max_eq_left (sub_nonneg.mpr h)]
    · have h : ¬ |u| < 1 := fun h => (abs_lt.mp h).1.not_ge hu.2
      simp [f, phi_zero h]
  have hright : (∫ u in t / δ..1, f u) = ∫ _ in t / δ..1, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rcases Set.mem_uIcc.mp hu with hu | hu
    · have h : t ≤ δ * u := by simpa [mul_comm] using (div_le_iff₀ hδ).mp hu.1
      simp [f, max_eq_right (sub_nonpos.mpr h)]
    · have h : ¬ |u| < 1 := fun h => (abs_lt.mp h).2.not_ge hu.1
      simp [f, phi_zero h]
  rw [hleft, hright]
  simp

private lemma psi_smooth {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ ∞ (psi δ) := by
  rw [funext (psi_formula hδ)]
  have hd : ContDiff ℝ ∞ (fun t : ℝ => t / δ) := contDiff_id.div_const δ
  have hm : ContDiff ℝ ∞ (fun u : ℝ => u * phi u) := contDiff_id.mul phi_smooth
  exact (contDiff_id.mul ((primitive_smooth phi_smooth).comp hd)).sub
    (contDiff_const.mul ((primitive_smooth hm).comp hd))

private noncomputable def avg (f : ℝ → ℝ) : ℝ :=
  ∫ u in (-1 : ℝ)..1, f u * phi u

private lemma avg_affine (a b : ℝ) : avg (fun u => a - b * u) = a := by
  unfold avg
  rw [integral_affine, phi_mass, phi_moment]
  ring

private lemma avg_const (a : ℝ) : avg (fun _ => a) = a := by
  simpa using avg_affine a 0

private lemma avg_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ u ∈ Set.Icc (-1 : ℝ) 1, f u ≤ g u) : avg f ≤ avg g := by
  unfold avg
  exact intervalIntegral.integral_mono_on (by norm_num)
    ((hf.mul phi_smooth.continuous).intervalIntegrable _ _)
    ((hg.mul phi_smooth.continuous).intervalIntegrable _ _)
    (fun u hu => mul_le_mul_of_nonneg_right (h u hu) (phi_nonneg u))

private lemma avg_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg (fun u => f u + g u) = avg f + avg g := by
  unfold avg
  simp_rw [add_mul]
  exact intervalIntegral.integral_add ((hf.mul phi_smooth.continuous).intervalIntegrable _ _)
    ((hg.mul phi_smooth.continuous).intervalIntegrable _ _)

private lemma avg_mul (r : ℝ) (f : ℝ → ℝ) : avg (fun u => r * f u) = r * avg f := by
  unfold avg
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul]

private lemma smoothMax_avg (δ a b : ℝ) :
    smoothMax δ a b = avg (fun u => max a (b - δ * u)) := by
  have he : (fun u => max a (b - δ * u)) = fun u => a + max (b - a - δ * u) 0 := by
    funext u
    rcases le_total a (b - δ * u) with h | h
    · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ b - a - δ * u)]
      ring
    · rw [max_eq_left h, max_eq_right (by linarith : b - a - δ * u ≤ 0), add_zero]
  rw [he, avg_add continuous_const (by fun_prop), avg_const]
  rfl

private lemma smoothMax_convex (δ : ℝ) :
    ConvexOn ℝ Set.univ (fun z : ℝ × ℝ => smoothMax δ z.1 z.2) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ r s hr hs hrs
  change smoothMax δ (r * x.1 + s * y.1) (r * x.2 + s * y.2) ≤
    r * smoothMax δ x.1 x.2 + s * smoothMax δ y.1 y.2
  rw [smoothMax_avg, smoothMax_avg, smoothMax_avg, ← avg_mul, ← avg_mul,
    ← avg_add (by fun_prop) (by fun_prop)]
  refine avg_mono (by fun_prop) (by fun_prop) ?_
  intro u _
  refine max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hr)
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hs)) ?_
  calc
    r * x.2 + s * y.2 - δ * u = r * (x.2 - δ * u) + s * (y.2 - δ * u) := by
      linear_combination δ * u * hrs
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hr)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hs)

private lemma smoothMax_mono (δ : ℝ) {a b c d : ℝ} (hac : a ≤ c) (hbd : b ≤ d) :
    smoothMax δ a b ≤ smoothMax δ c d := by
  rw [smoothMax_avg, smoothMax_avg]
  exact avg_mono (by fun_prop) (by fun_prop)
    (fun _ _ => max_le_max hac (sub_le_sub_right hbd _))

private lemma smoothMax_lower (δ a b : ℝ) : max a b ≤ smoothMax δ a b := by
  rw [smoothMax_avg]
  apply max_le
  · exact (avg_const a).symm.le.trans
      (avg_mono continuous_const (by fun_prop) (fun _ _ => le_max_left _ _))
  · exact (avg_affine b δ).symm.le.trans
      (avg_mono (by fun_prop) (by fun_prop) (fun _ _ => le_max_right _ _))

private lemma smoothMax_upper {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    smoothMax δ a b ≤ max a b + δ / 2 := by
  rw [smoothMax_avg]
  refine le_trans ?_ (avg_affine (max a b + δ / 2) (δ / 2)).le
  refine avg_mono (by fun_prop) (by fun_prop) ?_
  intro u hu
  apply max_le
  · linarith [le_max_left a b, mul_le_mul_of_nonneg_left hu.2 hδ.le]
  · linarith [le_max_right a b, mul_le_mul_of_nonneg_left hu.1 hδ.le]

theorem solution (δ : ℝ) (hδ : 0 < δ) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => smoothMax δ z.1 z.2) ∧
    ConvexOn ℝ Set.univ (fun z : ℝ × ℝ => smoothMax δ z.1 z.2) ∧
    (∀ b : ℝ, Monotone (fun a : ℝ => smoothMax δ a b)) ∧
    (∀ a : ℝ, Monotone (fun b : ℝ => smoothMax δ a b)) ∧
    (∀ a b : ℝ, max a b ≤ smoothMax δ a b ∧ smoothMax δ a b ≤ max a b + δ / 2) ∧
    (∀ a b : ℝ, δ ≤ a - b → smoothMax δ a b = a) ∧
    (∀ a b : ℝ, δ ≤ b - a → smoothMax δ a b = b) := by
  refine ⟨contDiff_fst.add ((psi_smooth hδ).comp (contDiff_snd.sub contDiff_fst)),
    smoothMax_convex δ, fun _ _ _ h => smoothMax_mono δ h le_rfl,
    fun _ _ _ h => smoothMax_mono δ le_rfl h,
    fun a b => ⟨smoothMax_lower δ a b, smoothMax_upper hδ a b⟩, ?_, ?_⟩
  · intro a b h
    refine le_antisymm ?_ ((le_max_left _ _).trans (smoothMax_lower δ a b))
    rw [smoothMax_avg]
    refine le_trans ?_ (avg_const a).le
    refine avg_mono (by fun_prop) continuous_const ?_
    intro u hu
    exact max_le le_rfl (by linarith [mul_le_mul_of_nonneg_left hu.1 hδ.le])
  · intro a b h
    refine le_antisymm ?_ ((le_max_right _ _).trans (smoothMax_lower δ a b))
    rw [smoothMax_avg]
    refine le_trans ?_ (avg_affine b δ).le
    refine avg_mono (by fun_prop) (by fun_prop) ?_
    intro u hu
    exact max_le (by linarith [mul_le_mul_of_nonneg_left hu.2 hδ.le]) le_rfl
