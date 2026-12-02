-- Prove2me | solution 1 for LL_BoxSides1201.norm_box_right_grid
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-01T22:03:29.762282+00:00
-- url     : https://prove2.me/submissions/d7c5bab4-8f5b-466a-aa2a-e34e0cd6f6f1

import Mathlib

open Real Complex

section BoxGridHelpers

open MeasureTheory Filter Topology Set

private noncomputable def bern2 (u : ℝ) : ℝ := (u ^ 2 - u + 1 / 6) / 2

private lemma abs_bern2_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : |bern2 u| ≤ 1 / 12 := by
  unfold bern2; rw [abs_le]; constructor <;> nlinarith

private lemma hasDerivAt_ofReal_add_cpow {c u : ℝ} (hcu : 0 < c + u) (z : ℂ) :
    HasDerivAt (fun t : ℝ => ((c + t : ℝ) : ℂ) ^ z) (z * ((c + u : ℝ) : ℂ) ^ (z - 1)) u := by
  have h1 : HasDerivAt (fun t : ℝ => c + t) 1 u := by
    simpa using (hasDerivAt_id u).const_add c
  have hslit : ((c + u : ℝ) : ℂ) ∈ Complex.slitPlane := Or.inl (by simp [hcu])
  have h2 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ z) (z * ((c + u : ℝ) : ℂ) ^ (z - 1)) (c + u) := by
    simpa using ((hasDerivAt_id ((c + u : ℝ) : ℂ)).cpow_const hslit).comp_ofReal
  simpa [Function.comp_def] using h2.scomp u h1

private lemma em2_unit_step {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : s ≠ 1) :
    (c : ℂ) ^ (-s) =
      ((c : ℂ) ^ (1 - s) - ((c + 1 : ℝ) : ℂ) ^ (1 - s)) / (s - 1) +
      ((c : ℂ) ^ (-s) - ((c + 1 : ℝ) : ℂ) ^ (-s)) / 2 +
      (s * (c : ℂ) ^ (-s - 1) - s * ((c + 1 : ℝ) : ℂ) ^ (-s - 1)) / 12 -
      s * (s + 1) * ∫ u in (0 : ℝ)..1, (bern2 u : ℂ) * ((c + u : ℝ) : ℂ) ^ (-s - 2) := by
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  let G : ℝ → ℂ := fun u =>
    -(((c + u : ℝ) : ℂ) ^ (1 - s)) / (s - 1) -
    (((u - 1 / 2 : ℝ) : ℂ)) * ((c + u : ℝ) : ℂ) ^ (-s) -
    s * (bern2 u : ℂ) * ((c + u : ℝ) : ℂ) ^ (-s - 1)
  let g : ℝ → ℂ := fun u =>
    s * (s + 1) * ((bern2 u : ℂ) * ((c + u : ℝ) : ℂ) ^ (-s - 2))
  have hG : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt G (g u) u := by
    intro u hu
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have hcu : 0 < c + u := by linarith [hu.1]
    have hd1 := (hasDerivAt_ofReal_add_cpow hcu (1 - s)).neg.div_const (s - 1)
    have hp1 : HasDerivAt (fun t : ℝ => ((t - 1 / 2 : ℝ) : ℂ)) (1 : ℂ) u := by
      have : HasDerivAt (fun t : ℝ => t - 1 / 2) 1 u := by simpa using (hasDerivAt_id u).sub_const (1 / 2 : ℝ)
      simpa using this.ofReal_comp
    have hd2 := hp1.mul (hasDerivAt_ofReal_add_cpow hcu (-s))
    have hp2 : HasDerivAt (fun t : ℝ => (bern2 t : ℂ)) (((u - 1 / 2 : ℝ) : ℂ)) u := by
      have hbern : HasDerivAt bern2 (u - 1 / 2) u := by
        unfold bern2
        have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
        exact (((hsq.sub (hasDerivAt_id u)).add_const (1 / 6 : ℝ)).div_const 2).congr_deriv (by ring)
      exact hbern.ofReal_comp
    have hd3 := (hp2.const_mul s).mul (hasDerivAt_ofReal_add_cpow hcu (-s - 1))
    have htot := (hd1.sub hd2).sub hd3
    have he1 : 1 - s - 1 = -s := by ring
    have he2 : -s - 1 - 1 = -s - 2 := by ring
    exact htot.congr_deriv (by
      simp only [g]
      rw [he1, he2]
      field_simp [hs1]
      ring)
  have hint : IntervalIntegrable g volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.mul ?_ ?_)
    · exact Complex.continuous_ofReal.comp_continuousOn (by unfold bern2; fun_prop)
    · intro u hu
      have hcu : 0 < c + u := by linarith [hu.1]
      exact (hasDerivAt_ofReal_add_cpow hcu (-s - 2)).continuousAt.continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint
  have hmul : ∫ u in (0 : ℝ)..1, g u =
      s * (s + 1) * ∫ u in (0 : ℝ)..1, (bern2 u : ℂ) * ((c + u : ℝ) : ℂ) ^ (-s - 2) :=
    intervalIntegral.integral_const_mul _ _
  rw [hmul] at hftc
  have hG1 : G 1 = -(((c + 1 : ℝ) : ℂ) ^ (1 - s)) / (s - 1) - (1 / 2 : ℂ) * ((c + 1 : ℝ) : ℂ) ^ (-s) -
      s * (1 / 12 : ℂ) * ((c + 1 : ℝ) : ℂ) ^ (-s - 1) := by
    simp only [G, bern2]; push_cast; ring
  have hG0 : G 0 = -((c : ℂ) ^ (1 - s)) / (s - 1) + (1 / 2 : ℂ) * (c : ℂ) ^ (-s) -
      s * (1 / 12 : ℂ) * (c : ℂ) ^ (-s - 1) := by
    simp only [G, bern2, add_zero]; push_cast; ring
  rw [hG1, hG0] at hftc
  rw [hftc]; ring

private noncomputable def em2Term (α : ℝ) (N m : ℕ) (s : ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..1, (bern2 u : ℂ) * ((((N + m : ℕ) : ℝ) + α + u : ℝ) : ℂ) ^ (-s - 2)

private lemma em2Term_norm_le {α : ℝ} (hα : 0 < α) (N m : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖em2Term α N m s‖ ≤
      ((((N + m : ℕ) : ℝ) + α) ^ (-s.re - 1) - (((N + m + 1 : ℕ) : ℝ) + α) ^ (-s.re - 1)) /
        (12 * (s.re + 1)) := by
  set c : ℝ := ((N + m : ℕ) : ℝ) + α
  have hc : 0 < c := by positivity
  have hbound : ∀ u ∈ Ioc (0 : ℝ) 1,
      ‖(bern2 u : ℂ) * ((c + u : ℝ) : ℂ) ^ (-s - 2)‖ ≤ (1 / 12 : ℝ) * (c + u) ^ (-s.re - 2) := by
    intro u hu
    have hcu : 0 < c + u := by linarith [hu.1]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hcu]
    have hre : (-s - 2).re = -s.re - 2 := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_right (abs_bern2_le hu.1.le hu.2) (Real.rpow_nonneg hcu.le _)
  have hint_g : IntervalIntegrable (fun u : ℝ => (1 / 12 : ℝ) * (c + u) ^ (-s.re - 2)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine ContinuousOn.mul continuousOn_const ?_
    intro u hu
    have hcu : 0 < c + u := by linarith [hu.1]
    exact (Real.continuousAt_rpow_const (c + u) (-s.re - 2) (Or.inl hcu.ne')).comp
      (continuousAt_const.add continuousAt_id) |>.continuousWithinAt
  have hle := intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (0 : ℝ) ≤ 1)
    (Eventually.of_forall hbound) hint_g
  have hftc : ∫ u in (0 : ℝ)..1, (1 / 12 : ℝ) * (c + u) ^ (-s.re - 2) =
      (c ^ (-s.re - 1) - (c + 1) ^ (-s.re - 1)) / (12 * (s.re + 1)) := by
    let F : ℝ → ℝ := fun u => -(c + u) ^ (-s.re - 1) / (12 * (s.re + 1))
    have hF : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt F ((1 / 12 : ℝ) * (c + u) ^ (-s.re - 2)) u := by
      intro u hu
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      have hcu : 0 < c + u := by linarith [hu.1]
      have h1 : HasDerivAt (fun t : ℝ => c + t) 1 u := by simpa using (hasDerivAt_id u).const_add c
      have h2 := ((h1.rpow_const (p := -s.re - 1) (Or.inl hcu.ne')).neg).div_const (12 * (s.re + 1))
      exact h2.congr_deriv (by
        have hne : s.re + 1 ≠ 0 := by linarith
        have hexp : -s.re - 1 - 1 = -s.re - 2 := by ring
        rw [hexp]; field_simp [hne]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint_g]; simp only [F, add_zero]; ring
  have hc1 : c + 1 = ((N + m + 1 : ℕ) : ℝ) + α := by simp only [c]; push_cast; ring
  rw [hftc, hc1] at hle
  exact hle

private lemma em2Term_norm_le_param (N m : ℕ) {α : ℝ} {s : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hre : δ ≤ s.re) (h1 : 1 ≤ ((N + m : ℕ) : ℝ) + α) :
    ‖em2Term α N m s‖ ≤
      ((((N + m : ℕ) : ℝ) + α) ^ (-δ - 1) - (((N + m + 1 : ℕ) : ℝ) + α) ^ (-δ - 1)) /
        (12 * (δ + 1)) := by
  set c : ℝ := ((N + m : ℕ) : ℝ) + α
  have hbound : ∀ u ∈ Ioc (0 : ℝ) 1,
      ‖(bern2 u : ℂ) * ((c + u : ℝ) : ℂ) ^ (-s - 2)‖ ≤ (1 / 12 : ℝ) * (c + u) ^ (-δ - 2) := by
    intro u hu
    have hcu1 : 1 ≤ c + u := by linarith [hu.1]
    have hcu : 0 < c + u := by linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hcu]
    have hre' : (-s - 2).re = -s.re - 2 := by simp
    rw [hre']
    have hrp : (c + u) ^ (-s.re - 2) ≤ (c + u) ^ (-δ - 2) :=
      Real.rpow_le_rpow_of_exponent_le hcu1 (by linarith)
    exact mul_le_mul (abs_bern2_le hu.1.le hu.2) hrp (Real.rpow_nonneg hcu.le _) (by norm_num)
  have hint_g : IntervalIntegrable (fun u : ℝ => (1 / 12 : ℝ) * (c + u) ^ (-δ - 2)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine ContinuousOn.mul continuousOn_const ?_
    intro u hu
    have hcu : 0 < c + u := by linarith [hu.1]
    exact (Real.continuousAt_rpow_const (c + u) (-δ - 2) (Or.inl hcu.ne')).comp
      (continuousAt_const.add continuousAt_id) |>.continuousWithinAt
  have hle := intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (0 : ℝ) ≤ 1)
    (Eventually.of_forall hbound) hint_g
  have hftc : ∫ u in (0 : ℝ)..1, (1 / 12 : ℝ) * (c + u) ^ (-δ - 2) =
      (c ^ (-δ - 1) - (c + 1) ^ (-δ - 1)) / (12 * (δ + 1)) := by
    let F : ℝ → ℝ := fun u => -(c + u) ^ (-δ - 1) / (12 * (δ + 1))
    have hF : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt F ((1 / 12 : ℝ) * (c + u) ^ (-δ - 2)) u := by
      intro u hu
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      have hcu : 0 < c + u := by linarith [hu.1]
      have h1' : HasDerivAt (fun t : ℝ => c + t) 1 u := by simpa using (hasDerivAt_id u).const_add c
      have h2 := ((h1'.rpow_const (p := -δ - 1) (Or.inl hcu.ne')).neg).div_const (12 * (δ + 1))
      exact h2.congr_deriv (by
        have hne : δ + 1 ≠ 0 := by linarith
        have hexp : -δ - 1 - 1 = -δ - 2 := by ring
        rw [hexp]; field_simp [hne]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint_g]; simp only [F, add_zero]; ring
  have hc1 : c + 1 = ((N + m + 1 : ℕ) : ℝ) + α := by simp only [c]; push_cast; ring
  rw [hftc, hc1] at hle; exact hle

private lemma em2Term_zero_norm_le {α : ℝ} (hα : 0 < α) (N : ℕ) {s : ℂ} {M : ℝ}
    (hs0 : 0 < s.re) (hM : s.re ≤ M) :
    ‖em2Term α N 0 s‖ ≤ max (α ^ (-M - 2)) 1 / 12 := by
  set c : ℝ := ((N + 0 : ℕ) : ℝ) + α
  have hbound : ∀ u ∈ Ioc (0 : ℝ) 1,
      ‖(bern2 u : ℂ) * ((c + u : ℝ) : ℂ) ^ (-s - 2)‖ ≤ max (α ^ (-M - 2)) 1 / 12 := by
    intro u hu
    have hαcu : α ≤ c + u := by simp only [c]; linarith [hu.1, Nat.cast_nonneg (α := ℝ) N]
    have hcu : 0 < c + u := lt_of_lt_of_le hα hαcu
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hcu]
    have hre' : (-s - 2).re = -s.re - 2 := by simp
    rw [hre']
    have hrp : (c + u) ^ (-s.re - 2) ≤ max (α ^ (-M - 2)) 1 := by
      rcases le_or_gt (1 : ℝ) (c + u) with hge | hlt
      · exact le_trans (Real.rpow_le_one_of_one_le_of_nonpos hge (by linarith)) (le_max_right _ _)
      · have h1 : (c + u) ^ (-s.re - 2) ≤ (c + u) ^ (-M - 2) :=
          Real.rpow_le_rpow_of_exponent_ge hcu hlt.le (by linarith)
        have h2 : (c + u) ^ (-M - 2) ≤ α ^ (-M - 2) :=
          Real.rpow_le_rpow_of_nonpos hα hαcu (by linarith)
        exact le_trans (h1.trans h2) (le_max_left _ _)
    have h1 := mul_le_mul (abs_bern2_le hu.1.le hu.2) hrp (Real.rpow_nonneg hcu.le _) (by norm_num)
    linarith
  have hle := intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (0 : ℝ) ≤ 1)
    (Eventually.of_forall hbound) (intervalIntegrable_const (μ := volume))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  norm_num at hle
  exact (le_of_eq (by dsimp only [em2Term]; simp only [c, Complex.ofReal_add])).trans hle

private lemma continuousOn_log_add {c : ℝ} (hc : 0 < c) :
    ContinuousOn (fun u : ℝ => Complex.log ((c + u : ℝ) : ℂ)) (uIcc (0 : ℝ) 1) := by
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hreal : ContinuousOn (fun u : ℝ => ((Real.log (c + u) : ℝ) : ℂ)) (Icc (0 : ℝ) 1) := by
    intro u hu
    have hcu : 0 < c + u := by linarith [hu.1]
    exact (Complex.continuous_ofReal.continuousAt.comp
      ((Real.continuousAt_log hcu.ne').comp (continuousAt_const.add continuousAt_id))).continuousWithinAt
  exact hreal.congr fun u hu => by
    have hcu : 0 < c + u := by linarith [hu.1]
    exact (Complex.ofReal_log hcu.le).symm

private lemma em2Term_differentiable {α : ℝ} (hα : 0 < α) (N m : ℕ) :
    Differentiable ℂ (em2Term α N m) := by
  intro s₀
  set c : ℝ := ((N + m : ℕ) : ℝ) + α
  have hc : 0 < c := by positivity
  let F : ℂ → ℝ → ℂ := fun s u => (bern2 u : ℂ) * ((c + u : ℝ) : ℂ) ^ (-s - 2)
  let F' : ℂ → ℝ → ℂ := fun s u => -(F s u) * Complex.log ((c + u : ℝ) : ℂ)
  have hcont_F : ∀ s : ℂ, ContinuousOn (F s) (uIcc (0 : ℝ) 1) := by
    intro s
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn (by unfold bern2; fun_prop)) ?_
    intro u hu
    have hcu : 0 < c + u := by linarith [hu.1]
    exact (hasDerivAt_ofReal_add_cpow hcu (-s - 2)).continuousAt.continuousWithinAt
  have hcont_F' : ContinuousOn (F' s₀) (uIcc (0 : ℝ) 1) :=
    (hcont_F s₀).neg.mul (continuousOn_log_add hc)
  let B : ℝ := max (c ^ (-(s₀.re - 1) - 2)) ((c + 1) ^ (-(s₀.re - 1) - 2)) +
    max (c ^ (-(s₀.re + 1) - 2)) ((c + 1) ^ (-(s₀.re + 1) - 2))
  let L : ℝ := max |Real.log c| |Real.log (c + 1)|
  have hsub : uIoc (0 : ℝ) 1 ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1), uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Ioc_subset_Icc_self
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball s₀ 1) (Metric.ball_mem_nhds s₀ zero_lt_one)
    (F := F) (F' := F') (bound := fun _ => B * L)
    (Eventually.of_forall fun s => ((hcont_F s).aestronglyMeasurable measurableSet_uIcc).mono_measure
      (Measure.restrict_mono hsub le_rfl))
    ((hcont_F s₀).intervalIntegrable)
    ((hcont_F'.aestronglyMeasurable measurableSet_uIcc).mono_measure
      (Measure.restrict_mono hsub le_rfl))
    (Eventually.of_forall fun u hu s hs => by
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      have hcu : 0 < c + u := by linarith [hu.1]
      have hcu1 : c ≤ c + u := by linarith [hu.1]
      have hcu2 : c + u ≤ c + 1 := by linarith [hu.2]
      have hre_lo : s₀.re - 1 ≤ s.re := by
        have hd : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)
        have hlt : ‖s - s₀‖ < 1 := by simpa [dist_eq_norm] using hs
        linarith [(abs_le.mp (hd.trans hlt.le)).1]
      have hre_hi : s.re ≤ s₀.re + 1 := by
        have hd : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)
        have hlt : ‖s - s₀‖ < 1 := by simpa [dist_eq_norm] using hs
        linarith [(abs_le.mp (hd.trans hlt.le)).2]
      have hbern : ‖(bern2 u : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]; unfold bern2; rw [abs_le]; constructor <;> nlinarith [hu.1, hu.2]
      have hlog : ‖Complex.log ((c + u : ℝ) : ℂ)‖ ≤ L := by
        rw [← Complex.ofReal_log hcu.le, Complex.norm_real, Real.norm_eq_abs]
        have h1 : Real.log c ≤ Real.log (c + u) := Real.log_le_log hc hcu1
        have h2 : Real.log (c + u) ≤ Real.log (c + 1) := Real.log_le_log hcu hcu2
        have a1 : -L ≤ Real.log c := by linarith [le_max_left |Real.log c| |Real.log (c + 1)|, neg_abs_le (Real.log c)]
        have a2 : Real.log (c + 1) ≤ L := le_trans (le_abs_self _) (le_max_right _ _)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hpow : ‖((c + u : ℝ) : ℂ) ^ (-s - 2)‖ ≤ B := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hcu]
        have hre : (-s - 2).re = -s.re - 2 := by simp
        rw [hre]
        have hB1 : 0 ≤ max (c ^ (-(s₀.re - 1) - 2)) ((c + 1) ^ (-(s₀.re - 1) - 2)) :=
          le_trans (Real.rpow_nonneg hc.le _) (le_max_left _ _)
        have hB2 : 0 ≤ max (c ^ (-(s₀.re + 1) - 2)) ((c + 1) ^ (-(s₀.re + 1) - 2)) :=
          le_trans (Real.rpow_nonneg hc.le _) (le_max_left _ _)
        rcases le_or_gt (1 : ℝ) (c + u) with hge | hlt
        · have h1 : (c + u) ^ (-s.re - 2) ≤ (c + u) ^ (-(s₀.re - 1) - 2) :=
            Real.rpow_le_rpow_of_exponent_le hge (by linarith)
          have h2 : (c + u) ^ (-(s₀.re - 1) - 2) ≤ max (c ^ (-(s₀.re - 1) - 2)) ((c + 1) ^ (-(s₀.re - 1) - 2)) := by
            rcases le_or_gt (0 : ℝ) (-(s₀.re - 1) - 2) with he | he
            · exact le_trans (Real.rpow_le_rpow hcu.le hcu2 he) (le_max_right _ _)
            · exact le_trans (Real.rpow_le_rpow_of_nonpos hc hcu1 he.le) (le_max_left _ _)
          linarith
        · have h1 : (c + u) ^ (-s.re - 2) ≤ (c + u) ^ (-(s₀.re + 1) - 2) :=
            Real.rpow_le_rpow_of_exponent_ge hcu hlt.le (by linarith)
          have h2 : (c + u) ^ (-(s₀.re + 1) - 2) ≤ max (c ^ (-(s₀.re + 1) - 2)) ((c + 1) ^ (-(s₀.re + 1) - 2)) := by
            rcases le_or_gt (0 : ℝ) (-(s₀.re + 1) - 2) with he | he
            · exact le_trans (Real.rpow_le_rpow hcu.le hcu2 he) (le_max_right _ _)
            · exact le_trans (Real.rpow_le_rpow_of_nonpos hc hcu1 he.le) (le_max_left _ _)
          linarith
      simp only [F', F, norm_mul, norm_neg]
      have h1 : ‖(bern2 u : ℂ)‖ * ‖((c + u : ℝ) : ℂ) ^ (-s - 2)‖ ≤ 1 * B :=
        mul_le_mul hbern hpow (norm_nonneg _) zero_le_one
      have h2 := mul_le_mul h1 hlog (norm_nonneg _) (by
        have : 0 ≤ B := le_trans (norm_nonneg _) hpow
        linarith)
      linarith)
    (intervalIntegrable_const (μ := volume))
    (Eventually.of_forall fun u hu s _ => by
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      have hcu : 0 < c + u := by linarith [hu.1]
      have hcuC : ((c + u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcu.ne'
      have hd_exp : HasDerivAt (fun w : ℂ => -w - 2) (-1 : ℂ) s := by
        simpa using (hasDerivAt_id s).neg.sub_const (2 : ℂ)
      have hd_pow := hd_exp.const_cpow (Or.inl hcuC)
      have hd_mul := hd_pow.const_mul (bern2 u : ℂ)
      exact hd_mul.congr_deriv (by dsimp only [F', F]; ring))
  exact hres.2.differentiableAt

private lemma telescoping_rpow_hasSum {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    HasSum (fun m : ℕ => (((m : ℝ) + a) ^ (-σ) - (((m + 1 : ℕ) : ℝ) + a) ^ (-σ))) (a ^ (-σ)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hsum : ∀ M : ℕ, ∑ m ∈ Finset.range M,
        (((m : ℝ) + a) ^ (-σ) - (((m + 1 : ℕ) : ℝ) + a) ^ (-σ)) =
        a ^ (-σ) - ((M : ℝ) + a) ^ (-σ) := by
      intro M; induction M with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    simp_rw [hsum]
    have ht : Tendsto (fun M : ℕ => ((M : ℝ) + a) ^ (-σ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun M : ℕ => (M : ℝ) + a) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact (tendsto_rpow_neg_atTop hσ).comp h1
    simpa using tendsto_const_nhds.sub ht
  · intro m
    have hm : 0 < (m : ℝ) + a := by positivity
    have hle : (m : ℝ) + a ≤ ((m + 1 : ℕ) : ℝ) + a := by push_cast; linarith
    linarith [Real.rpow_le_rpow_of_nonpos hm hle (by linarith : -σ ≤ 0)]

private lemma em2Sum_differentiableAt {α : ℝ} (hα : 0 < α) (N : ℕ) {s₀ : ℂ} (hs₀ : 0 < s₀.re) :
    DifferentiableAt ℂ (fun s => ∑' m : ℕ, em2Term α N m s) s₀ := by
  set δ : ℝ := s₀.re / 2
  set M : ℝ := s₀.re + 1
  set U : Set ℂ := {w : ℂ | δ < w.re ∧ w.re < M}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
  have hsU : s₀ ∈ U := ⟨by dsimp [δ]; linarith, by dsimp [M]; linarith⟩
  let u : ℕ → ℝ := fun m => match m with
    | 0 => max (α ^ (-M - 2)) 1 / 12
    | k + 1 => ((((N + (k + 1) : ℕ) : ℝ) + α) ^ (-δ - 1) -
        (((N + (k + 1) + 1 : ℕ) : ℝ) + α) ^ (-δ - 1)) / (12 * (δ + 1))
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    have hts := (telescoping_rpow_hasSum (a := ((N + 1 : ℕ) : ℝ) + α) (σ := δ + 1)
      (by positivity) (by dsimp [δ]; linarith)).div_const (12 * (δ + 1))
    refine hts.summable.congr fun k => ?_
    change (((k : ℝ) + (((N + 1 : ℕ) : ℝ) + α)) ^ (-(δ + 1)) -
        (((k + 1 : ℕ) : ℝ) + (((N + 1 : ℕ) : ℝ) + α)) ^ (-(δ + 1))) / (12 * (δ + 1)) =
      ((((N + (k + 1) : ℕ) : ℝ) + α) ^ (-δ - 1) -
        (((N + (k + 1) + 1 : ℕ) : ℝ) + α) ^ (-δ - 1)) / (12 * (δ + 1))
    have hc1 : (k : ℝ) + (((N + 1 : ℕ) : ℝ) + α) = ((N + (k + 1) : ℕ) : ℝ) + α := by push_cast; ring
    have hc2 : ((k + 1 : ℕ) : ℝ) + (((N + 1 : ℕ) : ℝ) + α) = ((N + (k + 1) + 1 : ℕ) : ℝ) + α := by
      push_cast; ring
    have he : -(δ + 1) = -δ - 1 := by ring
    rw [hc1, hc2, he]
  have hdom : ∀ (m : ℕ) (w : ℂ), w ∈ U → ‖em2Term α N m w‖ ≤ u m := by
    intro m w hw
    cases m with
    | zero => exact em2Term_zero_norm_le hα N (lt_trans (by dsimp [δ]; linarith) hw.1) hw.2.le
    | succ k =>
      have hge1 : 1 ≤ ((N + (k + 1) : ℕ) : ℝ) + α := by push_cast; linarith
      exact em2Term_norm_le_param N (k + 1) (by dsimp [δ]; linarith) hw.1.le hge1
  have hdon := Complex.differentiableOn_tsum_of_summable_norm hu
    (fun m => (em2Term_differentiable hα N m).differentiableOn) hU_open hdom
  exact hdon.differentiableAt (hU_open.mem_nhds hsU)

private lemma em2Sum_summable {α : ℝ} (hα : 0 < α) (N : ℕ) {s : ℂ} (hs : 0 < s.re) :
    Summable (fun m : ℕ => em2Term α N m s) := by
  refine Summable.of_norm_bounded (g := fun m : ℕ =>
      ((((N + m : ℕ) : ℝ) + α) ^ (-s.re - 1) - (((N + m + 1 : ℕ) : ℝ) + α) ^ (-s.re - 1)) /
        (12 * (s.re + 1))) ?_ (fun m => em2Term_norm_le hα N m hs)
  have hts := (telescoping_rpow_hasSum (a := (N : ℝ) + α) (σ := s.re + 1)
    (by positivity) (by linarith)).div_const (12 * (s.re + 1))
  refine hts.summable.congr fun m => ?_
  have hm1 : (m : ℝ) + ((N : ℝ) + α) = ((N + m : ℕ) : ℝ) + α := by push_cast; ring
  have hm2 : ((m + 1 : ℕ) : ℝ) + ((N : ℝ) + α) = ((N + m + 1 : ℕ) : ℝ) + α := by push_cast; ring
  have he : -(s.re + 1) = -s.re - 1 := by ring
  rw [hm1, hm2, he]

private lemma em2Sum_norm_le {α : ℝ} (hα : 0 < α) (N : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖∑' m : ℕ, em2Term α N m s‖ ≤ ((N : ℝ) + α) ^ (-s.re - 1) / (12 * (s.re + 1)) := by
  have hts := (telescoping_rpow_hasSum (a := (N : ℝ) + α) (σ := s.re + 1)
    (by positivity) (by linarith)).div_const (12 * (s.re + 1))
  have he : -(s.re + 1) = -s.re - 1 := by ring
  rw [he] at hts
  have hts' : HasSum (fun m : ℕ =>
      ((((N + m : ℕ) : ℝ) + α) ^ (-s.re - 1) - (((N + m + 1 : ℕ) : ℝ) + α) ^ (-s.re - 1)) /
        (12 * (s.re + 1)))
      (((N : ℝ) + α) ^ (-s.re - 1) / (12 * (s.re + 1))) := by
    refine hts.congr_fun fun m => ?_
    have hm1 : (m : ℝ) + ((N : ℝ) + α) = ((N + m : ℕ) : ℝ) + α := by push_cast; ring
    have hm2 : ((m + 1 : ℕ) : ℝ) + ((N : ℝ) + α) = ((N + m + 1 : ℕ) : ℝ) + α := by push_cast; ring
    rw [hm1, hm2]
  have hs1 := (em2Sum_summable hα N hs).norm
  have hle1 : ‖∑' m : ℕ, em2Term α N m s‖ ≤ ∑' m : ℕ, ‖em2Term α N m s‖ :=
    norm_tsum_le_tsum_norm hs1
  have hle2 : (∑' m : ℕ, ‖em2Term α N m s‖) ≤ ∑' m : ℕ,
      ((((N + m : ℕ) : ℝ) + α) ^ (-s.re - 1) - (((N + m + 1 : ℕ) : ℝ) + α) ^ (-s.re - 1)) /
        (12 * (s.re + 1)) :=
    hs1.tsum_le_tsum (fun m => em2Term_norm_le hα N m hs) hts'.summable
  exact (hle1.trans hle2).trans_eq hts'.tsum_eq

private lemma isPreconnected_rightHalf_compl_one :
    IsPreconnected ({w : ℂ | 0 < w.re ∧ w ≠ 1}) := by
  have hpath : IsPathConnected ({w : ℂ | 0 < w.re ∧ w ≠ 1}) := by
    refine ⟨2, by simp, fun w hw => ?_⟩
    have pos_comb : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → 0 < (1 - t) * 2 + t * w.re := by
      intro t ht0 ht1
      by_cases h0 : t = 0
      · subst h0; norm_num
      · nlinarith [hw.1, lt_of_le_of_ne ht0 (Ne.symm h0)]
    by_cases him : w.im = 0
    · have hre : w.re ≠ 1 := by
        intro h; apply hw.2; apply Complex.ext <;> simp [h, him]
      have seg : ∀ a b : ℂ, (∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • a + t • b ∈ {z : ℂ | 0 < z.re ∧ z ≠ 1}) →
          JoinedIn {z : ℂ | 0 < z.re ∧ z ≠ 1} a b := fun a b hab =>
        ⟨⟨⟨fun t => (1 - (t : ℝ)) • a + (t : ℝ) • b, by fun_prop⟩, by simp, by simp⟩,
          fun t => hab t t.2⟩
      have j1 : JoinedIn {z : ℂ | 0 < z.re ∧ z ≠ 1} 2 (2 + I) := seg 2 (2 + I) fun t ht => by
        refine ⟨by simp [Complex.real_smul]; linarith [ht.1, ht.2], fun h => ?_⟩
        have := congrArg Complex.re h; simp [Complex.real_smul] at this; linarith
      have j2 : JoinedIn {z : ℂ | 0 < z.re ∧ z ≠ 1} (2 + I) (w + I) := seg (2 + I) (w + I) fun t ht => by
        refine ⟨by simp [Complex.real_smul]; exact pos_comb ht.1 ht.2, fun h => ?_⟩
        have := congrArg Complex.im h; simp [Complex.real_smul, him] at this
      have j3 : JoinedIn {z : ℂ | 0 < z.re ∧ z ≠ 1} (w + I) w := seg (w + I) w fun t ht => by
        refine ⟨by simp [Complex.real_smul]; linarith [hw.1], fun h => ?_⟩
        have := congrArg Complex.re h; simp [Complex.real_smul] at this; exact hre (by linarith)
      exact (j1.trans j2).trans j3
    · refine ⟨⟨⟨fun t => (1 - (t : ℝ)) • (2 : ℂ) + (t : ℝ) • w, by fun_prop⟩, by simp, by simp⟩, fun t => ?_⟩
      refine ⟨by simp [Complex.real_smul]; exact pos_comb t.2.1 t.2.2, fun h => ?_⟩
      have hre := congrArg Complex.re h
      have him' := congrArg Complex.im h
      simp [Complex.real_smul] at hre him'
      rcases him' with ht0 | hwi
      · rw [ht0] at hre; norm_num at hre
      · exact him hwi
  exact hpath.isConnected.isPreconnected

private lemma hurwitzZeta_em2_of_one_lt_re {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (N : ℕ)
    {s : ℂ} (hs : 1 < s.re) :
    HurwitzZeta.hurwitzZeta (α : UnitAddCircle) s =
      (∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-s)) +
        ((N : ℂ) + (α : ℂ)) ^ (1 - s) / (s - 1) +
        ((N : ℂ) + (α : ℂ)) ^ (-s) / 2 +
        s * ((N : ℂ) + (α : ℂ)) ^ (-s - 1) / 12 -
        s * (s + 1) * ∑' m : ℕ, em2Term α N m s := by
  have hsne : s ≠ 1 := by intro h; rw [h] at hs; norm_num at hs
  have hhas := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (a := α) ⟨hα0.le, hα1⟩ hs
  have hhas' : HasSum (fun n : ℕ => ((n : ℂ) + (α : ℂ)) ^ (-s)) (HurwitzZeta.hurwitzZeta (α : UnitAddCircle) s) := by
    refine hhas.congr_fun fun n => ?_
    rw [one_div, Complex.cpow_neg]
  have htail_has : HasSum (fun m : ℕ => (((N + m : ℕ) : ℂ) + (α : ℂ)) ^ (-s))
      (HurwitzZeta.hurwitzZeta (α : UnitAddCircle) s - ∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-s)) := by
    have htail' := (hasSum_nat_add_iff' N (f := fun n : ℕ => ((n : ℂ) + (α : ℂ)) ^ (-s))).mpr hhas'
    exact htail'.congr_fun fun m => by push_cast; ring_nf
  have hpart : ∀ M : ℕ,
      (∑ m ∈ Finset.range M, (((N + m : ℕ) : ℂ) + (α : ℂ)) ^ (-s)) =
        (((N : ℂ) + (α : ℂ)) ^ (1 - s) - ((N : ℂ) + (M : ℂ) + (α : ℂ)) ^ (1 - s)) / (s - 1) +
        (((N : ℂ) + (α : ℂ)) ^ (-s) - ((N : ℂ) + (M : ℂ) + (α : ℂ)) ^ (-s)) / 2 +
        (s * ((N : ℂ) + (α : ℂ)) ^ (-s - 1) - s * ((N : ℂ) + (M : ℂ) + (α : ℂ)) ^ (-s - 1)) / 12 -
        s * (s + 1) * ∑ m ∈ Finset.range M, em2Term α N m s := by
    intro M
    induction M with
    | zero => simp
    | succ k ih =>
      have hc : 0 < ((N + k : ℕ) : ℝ) + α := by positivity
      have hcast0 : ((((N + k : ℕ) : ℝ) + α : ℝ) : ℂ) = (N : ℂ) + (k : ℂ) + (α : ℂ) := by push_cast; ring
      have hcast1 : ((((N + k : ℕ) : ℝ) + α + 1 : ℝ) : ℂ) = (N : ℂ) + ((k + 1 : ℕ) : ℂ) + (α : ℂ) := by
        push_cast; ring
      have hst : ((N : ℂ) + (k : ℂ) + (α : ℂ)) ^ (-s) =
          (((N : ℂ) + (k : ℂ) + (α : ℂ)) ^ (1 - s) - ((N : ℂ) + ((k + 1 : ℕ) : ℂ) + (α : ℂ)) ^ (1 - s)) / (s - 1) +
          (((N : ℂ) + (k : ℂ) + (α : ℂ)) ^ (-s) - ((N : ℂ) + ((k + 1 : ℕ) : ℂ) + (α : ℂ)) ^ (-s)) / 2 +
          (s * ((N : ℂ) + (k : ℂ) + (α : ℂ)) ^ (-s - 1) -
            s * ((N : ℂ) + ((k + 1 : ℕ) : ℂ) + (α : ℂ)) ^ (-s - 1)) / 12 -
          s * (s + 1) * em2Term α N k s := by
        simpa only [hcast0, hcast1, em2Term] using em2_unit_step hc hsne
      have hbase_k : ((N + k : ℕ) : ℂ) + (α : ℂ) = (N : ℂ) + (k : ℂ) + (α : ℂ) := by push_cast; ring
      have hlhs : ∑ m ∈ Finset.range (k + 1), (((N + m : ℕ) : ℂ) + (α : ℂ)) ^ (-s) =
          (∑ m ∈ Finset.range k, (((N + m : ℕ) : ℂ) + (α : ℂ)) ^ (-s)) +
            ((N : ℂ) + (k : ℂ) + (α : ℂ)) ^ (-s) := by rw [Finset.sum_range_succ, hbase_k]
      rw [hlhs, congrArg₂ (· + ·) ih hst, Finset.sum_range_succ (f := fun m => em2Term α N m s)]
      ring
  have ht_cpow : ∀ {z : ℂ}, z.re < 0 →
      Tendsto (fun M : ℕ => ((N : ℂ) + (M : ℂ) + (α : ℂ)) ^ z) atTop (𝓝 0) := by
    intro z hz
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ M : ℕ, ‖((N : ℂ) + (M : ℂ) + (α : ℂ)) ^ z‖ = ((N : ℝ) + (M : ℝ) + α) ^ z.re := by
      intro M
      have hpos : 0 < (N : ℝ) + (M : ℝ) + α := by positivity
      rw [show (N : ℂ) + (M : ℂ) + (α : ℂ) = (((N : ℝ) + (M : ℝ) + α : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.norm_cpow_eq_rpow_re_of_pos hpos z
    simp_rw [hnorm]
    have hpos_neg : 0 < -z.re := by linarith
    have hgrow : Tendsto (fun M : ℕ => (N : ℝ) + (M : ℝ) + α) atTop atTop := by
      have : Tendsto (fun M : ℕ => (M : ℝ) + ((N : ℝ) + α)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact this.congr fun M => by ring
    simpa [Function.comp_def, neg_neg] using (tendsto_rpow_neg_atTop hpos_neg).comp hgrow
  have ht1 : Tendsto (fun M : ℕ => ((N : ℂ) + (M : ℂ) + (α : ℂ)) ^ (1 - s)) atTop (𝓝 0) :=
    ht_cpow (by simp; linarith)
  have ht2 : Tendsto (fun M : ℕ => ((N : ℂ) + (M : ℂ) + (α : ℂ)) ^ (-s)) atTop (𝓝 0) :=
    ht_cpow (by simp; linarith)
  have ht3 : Tendsto (fun M : ℕ => ((N : ℂ) + (M : ℂ) + (α : ℂ)) ^ (-s - 1)) atTop (𝓝 0) :=
    ht_cpow (by simp; linarith)
  have ht_em : Tendsto (fun M : ℕ => ∑ m ∈ Finset.range M, em2Term α N m s) atTop
      (𝓝 (∑' m : ℕ, em2Term α N m s)) :=
    (em2Sum_summable hα0 N (by linarith : 0 < s.re)).hasSum.tendsto_sum_nat
  have ht_rhs : Tendsto (fun M : ℕ => ∑ m ∈ Finset.range M, (((N + m : ℕ) : ℂ) + (α : ℂ)) ^ (-s)) atTop
      (𝓝 (((N : ℂ) + (α : ℂ)) ^ (1 - s) / (s - 1) +
        ((N : ℂ) + (α : ℂ)) ^ (-s) / 2 +
        s * ((N : ℂ) + (α : ℂ)) ^ (-s - 1) / 12 -
        s * (s + 1) * ∑' m : ℕ, em2Term α N m s)) := by
    simp_rw [hpart]
    have c1 := (tendsto_const_nhds (x := ((N : ℂ) + (α : ℂ)) ^ (1 - s)).sub ht1).div_const (s - 1)
    have c2 := (tendsto_const_nhds (x := ((N : ℂ) + (α : ℂ)) ^ (-s)).sub ht2).div_const (2 : ℂ)
    have c3 := (tendsto_const_nhds (x := s * ((N : ℂ) + (α : ℂ)) ^ (-s - 1)).sub (ht3.const_mul s)).div_const (12 : ℂ)
    have c4 := ht_em.const_mul (s * (s + 1))
    simpa using ((c1.add c2).add c3).sub c4
  have heq := tendsto_nhds_unique htail_has.tendsto_sum_nat ht_rhs
  have : HurwitzZeta.hurwitzZeta (α : UnitAddCircle) s =
      (∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-s)) +
      (HurwitzZeta.hurwitzZeta (α : UnitAddCircle) s - ∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-s)) := by ring
  rw [this, heq]; ring

private lemma hurwitzZeta_em2_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (N : ℕ)
    {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    HurwitzZeta.hurwitzZeta (α : UnitAddCircle) s =
      (∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-s)) +
        ((N : ℂ) + (α : ℂ)) ^ (1 - s) / (s - 1) +
        ((N : ℂ) + (α : ℂ)) ^ (-s) / 2 +
        s * ((N : ℂ) + (α : ℂ)) ^ (-s - 1) / 12 -
        s * (s + 1) * ∑' m : ℕ, em2Term α N m s := by
  let U : Set ℂ := {w : ℂ | 0 < w.re ∧ w ≠ 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton
  let f : ℂ → ℂ := fun w => HurwitzZeta.hurwitzZeta (α : UnitAddCircle) w
  let g : ℂ → ℂ := fun w =>
    (∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-w)) +
      ((N : ℂ) + (α : ℂ)) ^ (1 - w) / (w - 1) +
      ((N : ℂ) + (α : ℂ)) ^ (-w) / 2 +
      w * ((N : ℂ) + (α : ℂ)) ^ (-w - 1) / 12 -
      w * (w + 1) * ∑' m : ℕ, em2Term α N m w
  have hbase_ne : ∀ m : ℕ, ((m : ℂ) + (α : ℂ)) ≠ 0 := fun m => by
    have hm : 0 < (m : ℝ) + α := by positivity
    rw [show (m : ℂ) + (α : ℂ) = (((m : ℝ) + α : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr hm.ne'
  have hf : AnalyticOnNhd ℂ f U := by
    refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) hU_open
    exact (HurwitzZeta.differentiableAt_hurwitzZeta _ hw.2).differentiableWithinAt
  have hg : AnalyticOnNhd ℂ g U := by
    refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) hU_open
    have dsum : DifferentiableAt ℂ (fun z => ∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-z)) w := by
      refine DifferentiableAt.fun_sum fun n _ => ?_
      exact (differentiableAt_id.neg).const_cpow (Or.inl (hbase_ne n))
    have d1 : DifferentiableAt ℂ (fun z => ((N : ℂ) + (α : ℂ)) ^ (1 - z) / (z - 1)) w := by
      refine ((differentiableAt_id.const_sub 1).const_cpow (Or.inl (hbase_ne N))).div
        (differentiableAt_id.sub_const 1) (sub_ne_zero.mpr hw.2)
    have d2 : DifferentiableAt ℂ (fun z => ((N : ℂ) + (α : ℂ)) ^ (-z) / 2) w :=
      ((differentiableAt_id.neg).const_cpow (Or.inl (hbase_ne N))).div_const 2
    have d3 : DifferentiableAt ℂ (fun z => z * ((N : ℂ) + (α : ℂ)) ^ (-z - 1) / 12) w :=
      (differentiableAt_id.mul (((differentiableAt_id.neg.sub_const 1)).const_cpow
        (Or.inl (hbase_ne N)))).div_const 12
    have d4 : DifferentiableAt ℂ (fun z => z * (z + 1) * ∑' m : ℕ, em2Term α N m z) w :=
      (differentiableAt_id.mul (differentiableAt_id.add_const 1)).mul (em2Sum_differentiableAt hα0 N hw.1)
    exact ((((dsum.add d1).add d2).add d3).sub d4).differentiableWithinAt
  have hev : f =ᶠ[𝓝 (2 : ℂ)] g := by
    refine eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simp : (1 : ℝ) < (2 : ℂ).re)) fun w hw => ?_
    exact hurwitzZeta_em2_of_one_lt_re hα0 hα1 N hw
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_rightHalf_compl_one
    (⟨by simp, by norm_num⟩ : (2 : ℂ) ∈ U) hev ⟨hs, h1⟩

private lemma hurwitzZeta_em2_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (N : ℕ)
    {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    ‖HurwitzZeta.hurwitzZeta (α : UnitAddCircle) s -
      ((∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-s)) +
        ((N : ℂ) + (α : ℂ)) ^ (1 - s) / (s - 1) +
        ((N : ℂ) + (α : ℂ)) ^ (-s) / 2 +
        s * ((N : ℂ) + (α : ℂ)) ^ (-s - 1) / 12)‖ ≤
      ‖s‖ * ‖s + 1‖ / 12 * (((N : ℝ) + α) ^ (-s.re - 1)) / (s.re + 1) := by
  have heq := hurwitzZeta_em2_eq hα0 hα1 N hs h1
  rw [heq]
  have hsub :
      (∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-s)) +
        ((N : ℂ) + (α : ℂ)) ^ (1 - s) / (s - 1) +
        ((N : ℂ) + (α : ℂ)) ^ (-s) / 2 +
        s * ((N : ℂ) + (α : ℂ)) ^ (-s - 1) / 12 -
        s * (s + 1) * ∑' m : ℕ, em2Term α N m s -
      ((∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-s)) +
        ((N : ℂ) + (α : ℂ)) ^ (1 - s) / (s - 1) +
        ((N : ℂ) + (α : ℂ)) ^ (-s) / 2 +
        s * ((N : ℂ) + (α : ℂ)) ^ (-s - 1) / 12) =
      -(s * (s + 1) * ∑' m : ℕ, em2Term α N m s) := by ring
  rw [hsub, norm_neg, norm_mul, norm_mul]
  have hsum := em2Sum_norm_le hα0 N hs
  refine (mul_le_mul_of_nonneg_left hsum (mul_nonneg (norm_nonneg s) (norm_nonneg (s + 1)))).trans_eq ?_
  have hs1 : s.re + 1 ≠ 0 := by linarith
  field_simp [hs1]


private lemma exp_bound_n5 {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24)| ≤ |x| ^ 5 / 100 := by
  have h := Real.exp_bound hx (n := 5) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h ⊢; linarith [h]

private lemma exp_neg_sub_le {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    |Real.exp a - Real.exp b| ≤ |a - b| := by
  have one_side : ∀ u v : ℝ, u ≤ v → v ≤ 0 → Real.exp v - Real.exp u ≤ v - u := by
    intro u v huv hv
    have h1 : Real.exp v - Real.exp u = Real.exp v * (1 - Real.exp (u - v)) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    have h2 : 0 ≤ 1 - Real.exp (u - v) := by linarith [Real.exp_le_one_iff.mpr (by linarith : u - v ≤ 0)]
    have h3 : 1 - Real.exp (u - v) ≤ v - u := by linarith [Real.add_one_le_exp (u - v)]
    have h4 : Real.exp v ≤ 1 := Real.exp_le_one_iff.mpr hv
    rw [h1]; nlinarith [Real.exp_pos v]
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (by linarith [Real.exp_le_exp.mpr h]), abs_of_nonpos (by linarith)]
    linarith [one_side a b h hb]
  · rw [abs_of_nonneg (by linarith [Real.exp_le_exp.mpr h]), abs_of_nonneg (by linarith)]
    exact one_side b a h ha

private lemma exp_neg_approx {x q e_val ε : ℝ} (hx : x ≤ 0) (hq0 : q ≤ 0) (hq1 : |q| ≤ 1)
    (h : |x - q| + |q| ^ 5 / 100 + |(1 + q + q ^ 2 / 2 + q ^ 3 / 6 + q ^ 4 / 24) - e_val| ≤ ε) :
    |Real.exp x - e_val| ≤ ε := by
  have h1 := exp_neg_sub_le hx hq0
  have h2 := exp_bound_n5 hq1
  have h3 := abs_add_le (Real.exp q - (1 + q + q ^ 2 / 2 + q ^ 3 / 6 + q ^ 4 / 24))
    ((1 + q + q ^ 2 / 2 + q ^ 3 / 6 + q ^ 4 / 24) - e_val)
  calc |Real.exp x - e_val|
      = |(Real.exp x - Real.exp q) + ((Real.exp q - (1 + q + q ^ 2 / 2 + q ^ 3 / 6 + q ^ 4 / 24)) +
          ((1 + q + q ^ 2 / 2 + q ^ 3 / 6 + q ^ 4 / 24) - e_val))| := by ring_nf
    _ ≤ |Real.exp x - Real.exp q| + |(Real.exp q - (1 + q + q ^ 2 / 2 + q ^ 3 / 6 + q ^ 4 / 24)) +
          ((1 + q + q ^ 2 / 2 + q ^ 3 / 6 + q ^ 4 / 24) - e_val)| := abs_add_le _ _
    _ ≤ ε := by linarith


private lemma log2_bounds : (693147 / 1000000 : ℝ) < Real.log 2 ∧ Real.log 2 < 693148 / 1000000 :=
  ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩


private lemma norm_exp_I_eq_one (t : ℝ) : ‖Complex.exp ((t : ℂ) * I)‖ = 1 := by
  rw [Complex.norm_exp]; simp

private lemma norm_exp_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * I) - Complex.exp ((b : ℂ) * I)‖ ≤ |a - b| := by
  have h1 : ‖Complex.exp ((a : ℂ) * I) - Complex.exp ((b : ℂ) * I)‖ =
      ‖Complex.exp (((a - b : ℝ) : ℂ) * I) - 1‖ := by
    have heq : Complex.exp ((a : ℂ) * I) - Complex.exp ((b : ℂ) * I) =
        Complex.exp ((b : ℂ) * I) * (Complex.exp (((a - b : ℝ) : ℂ) * I) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [heq, norm_mul, norm_exp_I_eq_one, one_mul]
  rw [h1]
  have hre : (Complex.exp (((a - b : ℝ) : ℂ) * I) - 1).re = Real.cos (a - b) - 1 := by simp [Complex.exp_re]
  have him : (Complex.exp (((a - b : ℝ) : ℂ) * I) - 1).im = Real.sin (a - b) := by simp [Complex.exp_im]
  have hsq : ‖Complex.exp (((a - b : ℝ) : ℂ) * I) - 1‖ ^ 2 ≤ (a - b) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := a - b), Real.cos_sq_add_sin_sq (a - b)]
  nlinarith [norm_nonneg (Complex.exp (((a - b : ℝ) : ℂ) * I) - 1), sq_abs (a - b), abs_nonneg (a - b)]

private lemma norm_complex_le_re_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  have hsq : ‖z‖ ^ 2 ≤ (|z.re| + |z.im|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [sq_abs z.re, sq_abs z.im, abs_nonneg z.re, abs_nonneg z.im]
  nlinarith [norm_nonneg z, abs_nonneg z.re, abs_nonneg z.im]

private lemma norm_le_one_of_sq {a b : ℝ} (h : a ^ 2 + b ^ 2 ≤ 1) :
    ‖(a : ℂ) + (b : ℂ) * I‖ ≤ 1 := by
  have hsq : ‖(a : ℂ) + (b : ℂ) * I‖ ^ 2 ≤ 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simpa [sq] using h
  nlinarith [norm_nonneg ((a : ℂ) + (b : ℂ) * I)]

private lemma cpow2_step {z w w' : ℂ} {ε δ : ℝ}
    (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (h1 : ‖z - w‖ ≤ ε) (h2 : ‖w ^ 2 - w'‖ ≤ δ) :
    ‖z ^ 2 - w'‖ ≤ 2 * ε + δ := by
  have hsq : ‖z ^ 2 - w ^ 2‖ ≤ 2 * ε := by
    have : z ^ 2 - w ^ 2 = (z - w) * (z + w) := by ring
    rw [this, norm_mul]
    nlinarith [norm_add_le z w, norm_nonneg (z - w), norm_nonneg (z + w)]
  calc ‖z ^ 2 - w'‖ = ‖(z ^ 2 - w ^ 2) + (w ^ 2 - w')‖ := by ring_nf
    _ ≤ ‖z ^ 2 - w ^ 2‖ + ‖w ^ 2 - w'‖ := norm_add_le _ _
    _ ≤ 2 * ε + δ := by linarith

private lemma cis_small_approx {t q c0 s0 ε : ℝ} (hq : |q| ≤ 1)
    (h : |t - q| + |q| ^ 4 * (5 / 96) + |q| ^ 5 / 100 +
      |(1 - q ^ 2 / 2) - c0| + |-(q - q ^ 3 / 6) - s0| ≤ ε) :
    ‖Complex.exp ((-(t : ℝ) : ℂ) * I) - ((c0 : ℂ) + (s0 : ℂ) * I)‖ ≤ ε := by
  have h1 : ‖Complex.exp ((-(t : ℝ) : ℂ) * I) - Complex.exp ((-(q : ℝ) : ℂ) * I)‖ ≤ |t - q| := by
    have h0 := norm_exp_I_sub_le (-t) (-q)
    rw [show |-t - -q| = |t - q| by rw [show -t - -q = -(t - q) by ring, abs_neg]] at h0
    simpa using h0
  have h2 : ‖Complex.exp ((-(q : ℝ) : ℂ) * I) - ((c0 : ℂ) + (s0 : ℂ) * I)‖ ≤
      |Real.cos q - c0| + |-Real.sin q - s0| := by
    have hle := norm_complex_le_re_im (Complex.exp ((-(q : ℝ) : ℂ) * I) - ((c0 : ℂ) + (s0 : ℂ) * I))
    simpa [Complex.exp_re, Complex.exp_im, Real.cos_neg, Real.sin_neg] using hle
  have hc := Real.cos_bound hq; have hs := Real.sin_bound hq
  have h3 : |Real.cos q - c0| ≤ |q| ^ 4 * (5 / 96) + |(1 - q ^ 2 / 2) - c0| := by
    calc |Real.cos q - c0| = |(Real.cos q - (1 - q ^ 2 / 2)) + ((1 - q ^ 2 / 2) - c0)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  have h4 : |-Real.sin q - s0| ≤ |q| ^ 5 / 100 + |-(q - q ^ 3 / 6) - s0| := by
    calc |-Real.sin q - s0| = |-(Real.sin q - (q - q ^ 3 / 6)) + (-(q - q ^ 3 / 6) - s0)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ = _ := by rw [abs_neg]
      _ ≤ _ := by linarith
  calc ‖Complex.exp ((-(t : ℝ) : ℂ) * I) - ((c0 : ℂ) + (s0 : ℂ) * I)‖
      = ‖(Complex.exp ((-(t : ℝ) : ℂ) * I) - Complex.exp ((-(q : ℝ) : ℂ) * I)) +
          (Complex.exp ((-(q : ℝ) : ℂ) * I) - ((c0 : ℂ) + (s0 : ℂ) * I))‖ := by ring_nf
    _ ≤ _ := norm_add_le _ _
    _ ≤ ε := by linarith

private lemma cis_16_approx {θ q c0 s0 c1 s1 c2 s2 c3 s3 c4 s4 ε0 ε : ℝ}
    (hq : |q| ≤ 1)
    (h0 : |θ / 16 - q| + |q| ^ 4 * (5 / 96) + |q| ^ 5 / 100 +
      |(1 - q ^ 2 / 2) - c0| + |-(q - q ^ 3 / 6) - s0| ≤ ε0)
    (hsq0 : c0 ^ 2 + s0 ^ 2 ≤ 1) (hsq1 : c1 ^ 2 + s1 ^ 2 ≤ 1)
    (hsq2 : c2 ^ 2 + s2 ^ 2 ≤ 1) (hsq3 : c3 ^ 2 + s3 ^ 2 ≤ 1)
    (hstep : 16 * ε0 +
      8 * (|(c0 ^ 2 - s0 ^ 2) - c1| + |2 * c0 * s0 - s1|) +
      4 * (|(c1 ^ 2 - s1 ^ 2) - c2| + |2 * c1 * s1 - s2|) +
      2 * (|(c2 ^ 2 - s2 ^ 2) - c3| + |2 * c2 * s2 - s3|) +
      (|(c3 ^ 2 - s3 ^ 2) - c4| + |2 * c3 * s3 - s4|) ≤ ε) :
    ‖Complex.exp ((-(θ : ℝ) : ℂ) * I) - ((c4 : ℂ) + (s4 : ℂ) * I)‖ ≤ ε := by
  have heq : ∀ u : ℝ, Complex.exp ((-(u : ℝ) : ℂ) * I) ^ 2 = Complex.exp ((-((2 * u : ℝ)) : ℂ) * I) := fun u => by
    rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring
  have hsqerr : ∀ a b a' b' : ℝ,
      ‖((a : ℂ) + (b : ℂ) * I) ^ 2 - ((a' : ℂ) + (b' : ℂ) * I)‖ ≤ |(a ^ 2 - b ^ 2) - a'| + |2 * a * b - b'| := by
    intro a b a' b'
    have hle := norm_complex_le_re_im (((a : ℂ) + (b : ℂ) * I) ^ 2 - ((a' : ℂ) + (b' : ℂ) * I))
    have hre : (((a : ℂ) + (b : ℂ) * I) ^ 2 - ((a' : ℂ) + (b' : ℂ) * I)).re = (a ^ 2 - b ^ 2) - a' := by simp [sq]
    have him : (((a : ℂ) + (b : ℂ) * I) ^ 2 - ((a' : ℂ) + (b' : ℂ) * I)).im = 2 * a * b - b' := by
      simp [sq]; ring
    rwa [hre, him] at hle
  have hz : ∀ u : ℝ, ‖Complex.exp ((-(u : ℝ) : ℂ) * I)‖ ≤ 1 := fun u => by
    simpa using (norm_exp_I_eq_one (-u)).le
  have h1 := cis_small_approx hq h0
  have h2 := cpow2_step (hz (θ / 16)) (norm_le_one_of_sq hsq0) h1 (hsqerr c0 s0 c1 s1)
  rw [heq] at h2
  have h3 := cpow2_step (hz (2 * (θ / 16))) (norm_le_one_of_sq hsq1) h2 (hsqerr c1 s1 c2 s2)
  rw [heq] at h3
  have h4 := cpow2_step (hz (2 * (2 * (θ / 16)))) (norm_le_one_of_sq hsq2) h3 (hsqerr c2 s2 c3 s3)
  rw [heq] at h4
  have h5 := cpow2_step (hz (2 * (2 * (2 * (θ / 16))))) (norm_le_one_of_sq hsq3) h4 (hsqerr c3 s3 c4 s4)
  rw [heq] at h5
  have h16 : 2 * (2 * (2 * (2 * (θ / 16)))) = θ := by ring
  rw [h16] at h5
  linarith


private lemma LFunctionTrivChar₁_one_em2_N1 {w : ℂ} (hwre : 0 < w.re) (hw1 : w ≠ 1) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 w‖ ≤
      ‖(w - 1) + (2 + (w - 1) / 2 + w * (w - 1) / 24) * (2 : ℂ) ^ (-w)‖ +
        ‖w - 1‖ * ‖w‖ * ‖w + 1‖ * (2 : ℝ) ^ (-w.re - 1) / (12 * (w.re + 1)) := by
  have hf : DirichletCharacter.LFunctionTrivChar₁ 1 w = (w - 1) * riemannZeta w := by
    rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hw1,
      DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
  have hbd := hurwitzZeta_em2_bound (α := 1) (by norm_num) (by norm_num) 1 hwre hw1
  have hrw : HurwitzZeta.hurwitzZeta ((1 : ℝ) : UnitAddCircle) w = riemannZeta w := by
    rw [AddCircle.coe_period (1 : ℝ), HurwitzZeta.hurwitzZeta_zero]
  rw [hrw] at hbd
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add, Nat.cast_one,
    Complex.ofReal_one, Complex.one_cpow] at hbd
  have htwoC : (1 : ℂ) + 1 = 2 := by norm_num
  have htwoR : (1 : ℝ) + 1 = 2 := by norm_num
  rw [htwoC, htwoR] at hbd
  have h1s : (2 : ℂ) ^ (1 - w) = 2 * (2 : ℂ) ^ (-w) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_one]
  have h1w : (2 : ℂ) ^ (-w - 1) = (1 / 2 : ℂ) * (2 : ℂ) ^ (-w) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_neg_one]; ring
  have hwm : ‖(w - 1) * riemannZeta w -
        ((w - 1) + (2 + (w - 1) / 2 + w * (w - 1) / 24) * (2 : ℂ) ^ (-w))‖ ≤
      ‖w - 1‖ * ‖w‖ * ‖w + 1‖ * (2 : ℝ) ^ (-w.re - 1) / (12 * (w.re + 1)) := by
    have hsp : (w - 1) * riemannZeta w -
          ((w - 1) + (2 + (w - 1) / 2 + w * (w - 1) / 24) * (2 : ℂ) ^ (-w)) =
        (w - 1) * (riemannZeta w - (1 + (2 : ℂ) ^ (1 - w) / (w - 1) + (2 : ℂ) ^ (-w) / 2 +
          w * (2 : ℂ) ^ (-w - 1) / 12)) := by
      have hw0 : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
      rw [h1s, h1w]; field_simp [hw0]; ring
    rw [hsp, norm_mul]
    have hmul := mul_le_mul_of_nonneg_left hbd (norm_nonneg (w - 1))
    refine hmul.trans_eq ?_
    have h12 : w.re + 1 ≠ 0 := by linarith
    field_simp [h12]
  rw [hf]
  set M : ℂ := (w - 1) + (2 + (w - 1) / 2 + w * (w - 1) / 24) * (2 : ℂ) ^ (-w)
  calc ‖(w - 1) * riemannZeta w‖
      = ‖M + ((w - 1) * riemannZeta w - M)‖ := by ring_nf
    _ ≤ ‖M‖ + ‖(w - 1) * riemannZeta w - M‖ := norm_add_le _ _
    _ ≤ _ := by linarith

private lemma norm_le_of_sq {z : ℂ} {B : ℝ} (hB : 0 ≤ B) (h : z.re ^ 2 + z.im ^ 2 ≤ B ^ 2) :
    ‖z‖ ≤ B := by
  have hsq : ‖z‖ ^ 2 ≤ B ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]; exact h
  nlinarith [norm_nonneg z]

private lemma two_cpow_neg_eq {σ t : ℝ} :
    (2 : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) =
      (Real.exp (-(σ * Real.log 2)) : ℂ) * Complex.exp ((-(t * Real.log 2 : ℝ) : ℂ) * I) := by
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  rw [Complex.cpow_def_of_ne_zero h2ne]
  have hlog : Complex.log (2 : ℂ) = ((Real.log 2 : ℝ) : ℂ) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num)]
  rw [hlog, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma two_cpow_neg_approx {σ t e_val c4 s4 e_exp e_cis : ℝ}
    (he0 : 0 ≤ e_val) (he1 : e_val ≤ 1)
    (h_exp : |Real.exp (-(σ * Real.log 2)) - e_val| ≤ e_exp)
    (h_cis : ‖Complex.exp ((-(t * Real.log 2 : ℝ) : ℂ) * I) - ((c4 : ℂ) + (s4 : ℂ) * I)‖ ≤ e_cis) :
    ‖(2 : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) -
      ((e_val : ℂ) * ((c4 : ℂ) + (s4 : ℂ) * I))‖ ≤ e_exp + e_cis := by
  rw [two_cpow_neg_eq]
  set r : ℝ := Real.exp (-(σ * Real.log 2))
  set z : ℂ := Complex.exp ((-(t * Real.log 2 : ℝ) : ℂ) * I)
  set v : ℂ := (c4 : ℂ) + (s4 : ℂ) * I
  have hsp : (r : ℂ) * z - (e_val : ℂ) * v = ((r - e_val : ℝ) : ℂ) * z + (e_val : ℂ) * (z - v) := by
    push_cast; ring
  have hz1 : ‖z‖ = 1 := by simpa [z] using norm_exp_I_eq_one (-(t * Real.log 2))
  have hew : e_val * ‖z - v‖ ≤ e_cis :=
    (mul_le_mul he1 h_cis (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
  calc ‖(r : ℂ) * z - (e_val : ℂ) * v‖
      = ‖((r - e_val : ℝ) : ℂ) * z + (e_val : ℂ) * (z - v)‖ := by rw [hsp]
    _ ≤ ‖((r - e_val : ℝ) : ℂ) * z‖ + ‖(e_val : ℂ) * (z - v)‖ := norm_add_le _ _
    _ = |r - e_val| * 1 + e_val * ‖z - v‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg he0, hz1]
    _ ≤ e_exp + e_cis := by linarith

private lemma two_cpow_half_approx {σ t e_val c4 s4 e_exp e_cis : ℝ}
    (he0 : 0 ≤ e_val) (he1 : e_val ≤ 1)
    (h_exp : |Real.exp (-((σ - 1) * Real.log 2)) - e_val| ≤ e_exp)
    (h_cis : ‖Complex.exp ((-(t * Real.log 2 : ℝ) : ℂ) * I) - ((c4 : ℂ) + (s4 : ℂ) * I)‖ ≤ e_cis) :
    ‖(2 : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) -
      ((((1 / 2 : ℝ) * e_val : ℝ) : ℂ) * ((c4 : ℂ) + (s4 : ℂ) * I))‖ ≤ (e_exp + e_cis) / 2 := by
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  have hsplit : (2 : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) =
      (1 / 2 : ℂ) * (2 : ℂ) ^ (-(((σ - 1 : ℝ) : ℂ) + (t : ℂ) * I)) := by
    have hpow : -((σ : ℂ) + (t : ℂ) * I) = (-1 : ℂ) + -(((σ - 1 : ℝ) : ℂ) + (t : ℂ) * I) := by
      push_cast; ring
    rw [hpow, Complex.cpow_add _ _ h2ne, Complex.cpow_neg_one]; ring
  have hsub := two_cpow_neg_approx he0 he1 h_exp h_cis
  rw [hsplit]
  have hfac : (1 / 2 : ℂ) * (2 : ℂ) ^ (-(((σ - 1 : ℝ) : ℂ) + (t : ℂ) * I)) -
      ((((1 / 2 : ℝ) * e_val : ℝ) : ℂ) * ((c4 : ℂ) + (s4 : ℂ) * I)) =
      ((1 / 2 : ℝ) : ℂ) * ((2 : ℂ) ^ (-(((σ - 1 : ℝ) : ℂ) + (t : ℂ) * I)) -
        ((e_val : ℂ) * ((c4 : ℂ) + (s4 : ℂ) * I))) := by push_cast; ring
  rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  linarith

private lemma exp_7_10_approx :
    |Real.exp (-((7 / 10 : ℝ) * Real.log 2)) - (30789 / 50000)| ≤ 7 / 25000 := by
  have hx : -((7 / 10 : ℝ) * Real.log 2) ≤ 0 := neg_nonpos.mpr (mul_nonneg (by norm_num) (by linarith [log2_bounds.1]))
  have hd : |-((7 / 10 : ℝ) * Real.log 2) - (-1213 / 2500)| ≤ 1 / 250000 :=
    abs_le.mpr ⟨by linarith [log2_bounds.2], by linarith [log2_bounds.1]⟩
  exact exp_neg_approx (q := -1213 / 2500) hx (by norm_num) (by norm_num)
    (by norm_num at hd ⊢; linarith)

private lemma cis_am4_0 :
    ‖Complex.exp ((-((9 / 8) * Real.log 2 : ℝ) : ℂ) * I) -
      ((8887 / 12500 : ℝ) + (-2197 / 3125 : ℝ) * I)‖ ≤ 7 / 25000 := by
  have hd : |((9 / 8) * Real.log 2) / 16 - (2437 / 50000)| ≤ 1 / 250000 :=
    abs_le.mpr ⟨by linarith [log2_bounds.1], by linarith [log2_bounds.2]⟩
  exact cis_16_approx (q := 2437 / 50000) (c0 := 99881 / 100000) (s0 := -609 / 12500)
    (c1 := 24881 / 25000) (s1 := -2433 / 25000) (c2 := 98103 / 100000) (s2 := -19371 / 100000)
    (c3 := 92489 / 100000) (s3 := -38007 / 100000) (c4 := 8887 / 12500) (s4 := -2197 / 3125)
    (ε0 := 1 / 125000) (by norm_num) (by norm_num at hd ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma cis_am4_1 :
    ‖Complex.exp ((-((11 / 8) * Real.log 2 : ℝ) : ℂ) * I) -
      ((57909 / 100000 : ℝ) + (-10187 / 12500 : ℝ) * I)‖ ≤ 23 / 50000 := by
  have hd : |((11 / 8) * Real.log 2) / 16 - (5957 / 100000)| ≤ 3 / 1000000 :=
    abs_le.mpr ⟨by linarith [log2_bounds.1], by linarith [log2_bounds.2]⟩
  exact cis_16_approx (q := 5957 / 100000) (c0 := 49911 / 50000) (s0 := -5953 / 100000)
    (c1 := 99289 / 100000) (s1 := -2971 / 25000) (c2 := 9717 / 10000) (s2 := -23599 / 100000)
    (c3 := 1777 / 2000) (s3 := -22931 / 50000) (c4 := 57909 / 100000) (s4 := -10187 / 12500)
    (ε0 := 3 / 200000) (by norm_num) (by norm_num at hd ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma cis_am4_2 :
    ‖Complex.exp ((-((13 / 8) * Real.log 2 : ℝ) : ℂ) * I) -
      ((42989 / 100000 : ℝ) + (-9027 / 10000 : ℝ) * I)‖ ≤ 3 / 10000 := by
  have hd : |((13 / 8) * Real.log 2) / 16 - (44 / 625)| ≤ 3 / 1000000 :=
    abs_le.mpr ⟨by linarith [log2_bounds.1], by linarith [log2_bounds.2]⟩
  exact cis_16_approx (q := 44 / 625) (c0 := 12469 / 12500) (s0 := -3517 / 50000)
    (c1 := 99009 / 100000) (s1 := -14033 / 100000) (c2 := 48029 / 50000) (s2 := -27787 / 100000)
    (c3 := 1691 / 2000) (s3 := -53383 / 100000) (c4 := 42989 / 100000) (s4 := -9027 / 10000)
    (ε0 := 9 / 1000000) (by norm_num) (by norm_num at hd ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma cis_am4_3 :
    ‖Complex.exp ((-((15 / 8) * Real.log 2 : ℝ) : ℂ) * I) -
      ((13391 / 50000 : ℝ) + (-96331 / 100000 : ℝ) * I)‖ ≤ 27 / 100000 := by
  have hd : |((15 / 8) * Real.log 2) / 16 - (8123 / 100000)| ≤ 1 / 500000 :=
    abs_le.mpr ⟨by linarith [log2_bounds.1], by linarith [log2_bounds.2]⟩
  exact cis_16_approx (q := 8123 / 100000) (c0 := 9967 / 10000) (s0 := -4057 / 50000)
    (c1 := 49341 / 50000) (s1 := -8087 / 50000) (c2 := 18953 / 20000) (s2 := -31921 / 100000)
    (c3 := 39807 / 50000) (s3 := -60499 / 100000) (c4 := 13391 / 50000) (s4 := -96331 / 100000)
    (ε0 := 3 / 500000) (by norm_num) (by norm_num at hd ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


end BoxGridHelpers

theorem solution (k : ℕ) (hk : k < 4) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1
      (17 / 10 + (1 + ((k : ℂ) + 1 / 2) * (1 / 4)) * I)‖ ≤ 2 := by
  interval_cases k
  · set w : ℂ := 17 / 10 + (1 + ((0 : ℕ) + 1 / 2) * (1 / 4)) * I
    have hw : w = ((17 / 10 : ℝ) : ℂ) + ((9 / 8 : ℝ) : ℂ) * I := by
      dsimp only [w]; push_cast; ring
    have hwre : 0 < w.re := by simp [hw]
    have hw1 : w ≠ 1 := fun h => by
      have hi := congrArg Complex.im h; simp [hw] at hi
    have hle := LFunctionTrivChar₁_one_em2_N1 hwre hw1
    have ha := two_cpow_half_approx (σ := 17 / 10) (t := 9 / 8)
      (e_val := 30789 / 50000) (c4 := 8887 / 12500) (s4 := -2197 / 3125)
      (e_exp := 7 / 25000) (e_cis := 7 / 25000)
      (by norm_num) (by norm_num)
      (by simpa [show ((17 / 10 : ℝ) - 1) = 7 / 10 by norm_num] using exp_7_10_approx) cis_am4_0
    rw [← hw] at ha
    set a2 : ℂ := ((((1 / 2 : ℝ) * (30789 / 50000) : ℝ) : ℂ) * ((8887 / 12500 : ℂ) + (-2197 / 3125 : ℂ) * I))
    have ha' : ‖(2 : ℂ) ^ (-w) - a2‖ ≤ 7 / 25000 :=
      le_trans (le_of_eq (by dsimp only [a2]; congr 2; push_cast; ring)) (le_trans ha (by norm_num))
    have hm_approx : ‖(w - 1) + (2 + (w - 1) / 2 + w * (w - 1) / 24) * a2‖ ≤ 1561 / 1000 := by
      refine norm_le_of_sq (by norm_num) ?_
      simp [hw, a2, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]; norm_num
    have hc : ‖2 + (w - 1) / 2 + w * (w - 1) / 24‖ ≤ 1221 / 500 := by
      refine norm_le_of_sq (by norm_num) ?_
      simp [hw, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]; norm_num
    have hmain : ‖(w - 1) + (2 + (w - 1) / 2 + w * (w - 1) / 24) * (2 : ℂ) ^ (-w)‖ ≤
        (1561 / 1000) + (1221 / 500) * (7 / 25000) := by
      set c := 2 + (w - 1) / 2 + w * (w - 1) / 24
      calc ‖(w - 1) + c * (2 : ℂ) ^ (-w)‖
          = ‖((w - 1) + c * a2) + c * ((2 : ℂ) ^ (-w) - a2)‖ := by ring_nf
        _ ≤ ‖(w - 1) + c * a2‖ + ‖c * ((2 : ℂ) ^ (-w) - a2)‖ := norm_add_le _ _
        _ = ‖(w - 1) + c * a2‖ + ‖c‖ * ‖(2 : ℂ) ^ (-w) - a2‖ := by rw [norm_mul]
        _ ≤ (1561 / 1000) + (1221 / 500) * (7 / 25000) := by
            have := mul_le_mul hc ha' (norm_nonneg _) (by norm_num); linarith
    have h1 : ‖w - 1‖ ≤ 53 / 40 := by refine norm_le_of_sq (by norm_num) ?_; simp [hw]; norm_num
    have h0 : ‖w‖ ≤ 2039 / 1000 := by refine norm_le_of_sq (by norm_num) ?_; simp [hw]; norm_num
    have hp : ‖w + 1‖ ≤ 117 / 40 := by refine norm_le_of_sq (by norm_num) ?_; simp [hw]; norm_num
    have hrpow : (2 : ℝ) ^ (-w.re - 1) ≤ 30803 / 200000 := by
      have hwre_eq : w.re = 17 / 10 := by simp [hw]
      rw [hwre_eq]
      have hexp : (2 : ℝ) ^ (-(17 / 10 : ℝ) - 1) = (1 / 4 : ℝ) * Real.exp (-((7 / 10 : ℝ) * Real.log 2)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h14 : (1 / 4 : ℝ) = Real.exp (-(2 : ℝ) * Real.log 2) := by
          rw [show -(2 : ℝ) * Real.log 2 = -((2 : ℕ) * Real.log 2) by norm_num, Real.exp_neg,
            Real.exp_nat_mul, Real.exp_log (by norm_num)]; norm_num
        rw [h14, ← Real.exp_add]; congr 1; ring
      rw [hexp]
      have hexp_le : Real.exp (-((7 / 10 : ℝ) * Real.log 2)) ≤ 30803 / 50000 := by
        linarith [(abs_le.mp exp_7_10_approx).2]
      linarith
    have hdiv : ‖w - 1‖ * ‖w‖ * ‖w + 1‖ * (2 : ℝ) ^ (-w.re - 1) / (12 * (w.re + 1)) ≤
        (53 / 40) * (2039 / 1000) * (117 / 40) * (30803 / 200000) / (12 * (17 / 10 + 1)) := by
      have hwre_eq : w.re = 17 / 10 := by simp [hw]
      have p1 : ‖w - 1‖ * ‖w‖ ≤ (53 / 40) * (2039 / 1000) :=
        mul_le_mul h1 h0 (norm_nonneg _) (by norm_num)
      have p2 : ‖w - 1‖ * ‖w‖ * ‖w + 1‖ ≤ (53 / 40) * (2039 / 1000) * (117 / 40) :=
        mul_le_mul p1 hp (norm_nonneg _) (by norm_num)
      have p3 : ‖w - 1‖ * ‖w‖ * ‖w + 1‖ * (2 : ℝ) ^ (-w.re - 1) ≤
          (53 / 40) * (2039 / 1000) * (117 / 40) * (30803 / 200000) :=
        mul_le_mul p2 hrpow (Real.rpow_nonneg (by norm_num) _) (by norm_num)
      rw [hwre_eq] at p3 ⊢
      exact div_le_div_of_nonneg_right p3 (by norm_num)
    linarith
  · set w : ℂ := 17 / 10 + (1 + ((1 : ℕ) + 1 / 2) * (1 / 4)) * I
    have hw : w = ((17 / 10 : ℝ) : ℂ) + ((11 / 8 : ℝ) : ℂ) * I := by
      dsimp only [w]; push_cast; ring
    have hwre : 0 < w.re := by simp [hw]
    have hw1 : w ≠ 1 := fun h => by
      have hi := congrArg Complex.im h; simp [hw] at hi
    have hle := LFunctionTrivChar₁_one_em2_N1 hwre hw1
    have ha := two_cpow_half_approx (σ := 17 / 10) (t := 11 / 8)
      (e_val := 30789 / 50000) (c4 := 57909 / 100000) (s4 := -10187 / 12500)
      (e_exp := 7 / 25000) (e_cis := 23 / 50000)
      (by norm_num) (by norm_num)
      (by simpa [show ((17 / 10 : ℝ) - 1) = 7 / 10 by norm_num] using exp_7_10_approx) cis_am4_1
    rw [← hw] at ha
    set a2 : ℂ := ((((1 / 2 : ℝ) * (30789 / 50000) : ℝ) : ℂ) * ((57909 / 100000 : ℂ) + (-10187 / 12500 : ℂ) * I))
    have ha' : ‖(2 : ℂ) ^ (-w) - a2‖ ≤ 37 / 100000 :=
      le_trans (le_of_eq (by dsimp only [a2]; congr 2; push_cast; ring)) (le_trans ha (by norm_num))
    have hm_approx : ‖(w - 1) + (2 + (w - 1) / 2 + w * (w - 1) / 24) * a2‖ ≤ 811 / 500 := by
      refine norm_le_of_sq (by norm_num) ?_
      simp [hw, a2, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]; norm_num
    have hc : ‖2 + (w - 1) / 2 + w * (w - 1) / 24‖ ≤ 308 / 125 := by
      refine norm_le_of_sq (by norm_num) ?_
      simp [hw, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]; norm_num
    have hmain : ‖(w - 1) + (2 + (w - 1) / 2 + w * (w - 1) / 24) * (2 : ℂ) ^ (-w)‖ ≤
        (811 / 500) + (308 / 125) * (37 / 100000) := by
      set c := 2 + (w - 1) / 2 + w * (w - 1) / 24
      calc ‖(w - 1) + c * (2 : ℂ) ^ (-w)‖
          = ‖((w - 1) + c * a2) + c * ((2 : ℂ) ^ (-w) - a2)‖ := by ring_nf
        _ ≤ ‖(w - 1) + c * a2‖ + ‖c * ((2 : ℂ) ^ (-w) - a2)‖ := norm_add_le _ _
        _ = ‖(w - 1) + c * a2‖ + ‖c‖ * ‖(2 : ℂ) ^ (-w) - a2‖ := by rw [norm_mul]
        _ ≤ (811 / 500) + (308 / 125) * (37 / 100000) := by
            have := mul_le_mul hc ha' (norm_nonneg _) (by norm_num); linarith
    have h1 : ‖w - 1‖ ≤ 1543 / 1000 := by refine norm_le_of_sq (by norm_num) ?_; simp [hw]; norm_num
    have h0 : ‖w‖ ≤ 2187 / 1000 := by refine norm_le_of_sq (by norm_num) ?_; simp [hw]; norm_num
    have hp : ‖w + 1‖ ≤ 303 / 100 := by refine norm_le_of_sq (by norm_num) ?_; simp [hw]; norm_num
    have hrpow : (2 : ℝ) ^ (-w.re - 1) ≤ 30803 / 200000 := by
      have hwre_eq : w.re = 17 / 10 := by simp [hw]
      rw [hwre_eq]
      have hexp : (2 : ℝ) ^ (-(17 / 10 : ℝ) - 1) = (1 / 4 : ℝ) * Real.exp (-((7 / 10 : ℝ) * Real.log 2)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h14 : (1 / 4 : ℝ) = Real.exp (-(2 : ℝ) * Real.log 2) := by
          rw [show -(2 : ℝ) * Real.log 2 = -((2 : ℕ) * Real.log 2) by norm_num, Real.exp_neg,
            Real.exp_nat_mul, Real.exp_log (by norm_num)]; norm_num
        rw [h14, ← Real.exp_add]; congr 1; ring
      rw [hexp]
      have hexp_le : Real.exp (-((7 / 10 : ℝ) * Real.log 2)) ≤ 30803 / 50000 := by
        linarith [(abs_le.mp exp_7_10_approx).2]
      linarith
    have hdiv : ‖w - 1‖ * ‖w‖ * ‖w + 1‖ * (2 : ℝ) ^ (-w.re - 1) / (12 * (w.re + 1)) ≤
        (1543 / 1000) * (2187 / 1000) * (303 / 100) * (30803 / 200000) / (12 * (17 / 10 + 1)) := by
      have hwre_eq : w.re = 17 / 10 := by simp [hw]
      have p1 : ‖w - 1‖ * ‖w‖ ≤ (1543 / 1000) * (2187 / 1000) :=
        mul_le_mul h1 h0 (norm_nonneg _) (by norm_num)
      have p2 : ‖w - 1‖ * ‖w‖ * ‖w + 1‖ ≤ (1543 / 1000) * (2187 / 1000) * (303 / 100) :=
        mul_le_mul p1 hp (norm_nonneg _) (by norm_num)
      have p3 : ‖w - 1‖ * ‖w‖ * ‖w + 1‖ * (2 : ℝ) ^ (-w.re - 1) ≤
          (1543 / 1000) * (2187 / 1000) * (303 / 100) * (30803 / 200000) :=
        mul_le_mul p2 hrpow (Real.rpow_nonneg (by norm_num) _) (by norm_num)
      rw [hwre_eq] at p3 ⊢
      exact div_le_div_of_nonneg_right p3 (by norm_num)
    linarith
  · set w : ℂ := 17 / 10 + (1 + ((2 : ℕ) + 1 / 2) * (1 / 4)) * I
    have hw : w = ((17 / 10 : ℝ) : ℂ) + ((13 / 8 : ℝ) : ℂ) * I := by
      dsimp only [w]; push_cast; ring
    have hwre : 0 < w.re := by simp [hw]
    have hw1 : w ≠ 1 := fun h => by
      have hi := congrArg Complex.im h; simp [hw] at hi
    have hle := LFunctionTrivChar₁_one_em2_N1 hwre hw1
    have ha := two_cpow_half_approx (σ := 17 / 10) (t := 13 / 8)
      (e_val := 30789 / 50000) (c4 := 42989 / 100000) (s4 := -9027 / 10000)
      (e_exp := 7 / 25000) (e_cis := 3 / 10000)
      (by norm_num) (by norm_num)
      (by simpa [show ((17 / 10 : ℝ) - 1) = 7 / 10 by norm_num] using exp_7_10_approx) cis_am4_2
    rw [← hw] at ha
    set a2 : ℂ := ((((1 / 2 : ℝ) * (30789 / 50000) : ℝ) : ℂ) * ((42989 / 100000 : ℂ) + (-9027 / 10000 : ℂ) * I))
    have ha' : ‖(2 : ℂ) ^ (-w) - a2‖ ≤ 29 / 100000 :=
      le_trans (le_of_eq (by dsimp only [a2]; congr 2; push_cast; ring)) (le_trans ha (by norm_num))
    have hm_approx : ‖(w - 1) + (2 + (w - 1) / 2 + w * (w - 1) / 24) * a2‖ ≤ 339 / 200 := by
      refine norm_le_of_sq (by norm_num) ?_
      simp [hw, a2, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]; norm_num
    have hc : ‖2 + (w - 1) / 2 + w * (w - 1) / 24‖ ≤ 2489 / 1000 := by
      refine norm_le_of_sq (by norm_num) ?_
      simp [hw, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]; norm_num
    have hmain : ‖(w - 1) + (2 + (w - 1) / 2 + w * (w - 1) / 24) * (2 : ℂ) ^ (-w)‖ ≤
        (339 / 200) + (2489 / 1000) * (29 / 100000) := by
      set c := 2 + (w - 1) / 2 + w * (w - 1) / 24
      calc ‖(w - 1) + c * (2 : ℂ) ^ (-w)‖
          = ‖((w - 1) + c * a2) + c * ((2 : ℂ) ^ (-w) - a2)‖ := by ring_nf
        _ ≤ ‖(w - 1) + c * a2‖ + ‖c * ((2 : ℂ) ^ (-w) - a2)‖ := norm_add_le _ _
        _ = ‖(w - 1) + c * a2‖ + ‖c‖ * ‖(2 : ℂ) ^ (-w) - a2‖ := by rw [norm_mul]
        _ ≤ (339 / 200) + (2489 / 1000) * (29 / 100000) := by
            have := mul_le_mul hc ha' (norm_nonneg _) (by norm_num); linarith
    have h1 : ‖w - 1‖ ≤ 177 / 100 := by refine norm_le_of_sq (by norm_num) ?_; simp [hw]; norm_num
    have h0 : ‖w‖ ≤ 294 / 125 := by refine norm_le_of_sq (by norm_num) ?_; simp [hw]; norm_num
    have hp : ‖w + 1‖ ≤ 394 / 125 := by refine norm_le_of_sq (by norm_num) ?_; simp [hw]; norm_num
    have hrpow : (2 : ℝ) ^ (-w.re - 1) ≤ 30803 / 200000 := by
      have hwre_eq : w.re = 17 / 10 := by simp [hw]
      rw [hwre_eq]
      have hexp : (2 : ℝ) ^ (-(17 / 10 : ℝ) - 1) = (1 / 4 : ℝ) * Real.exp (-((7 / 10 : ℝ) * Real.log 2)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h14 : (1 / 4 : ℝ) = Real.exp (-(2 : ℝ) * Real.log 2) := by
          rw [show -(2 : ℝ) * Real.log 2 = -((2 : ℕ) * Real.log 2) by norm_num, Real.exp_neg,
            Real.exp_nat_mul, Real.exp_log (by norm_num)]; norm_num
        rw [h14, ← Real.exp_add]; congr 1; ring
      rw [hexp]
      have hexp_le : Real.exp (-((7 / 10 : ℝ) * Real.log 2)) ≤ 30803 / 50000 := by
        linarith [(abs_le.mp exp_7_10_approx).2]
      linarith
    have hdiv : ‖w - 1‖ * ‖w‖ * ‖w + 1‖ * (2 : ℝ) ^ (-w.re - 1) / (12 * (w.re + 1)) ≤
        (177 / 100) * (294 / 125) * (394 / 125) * (30803 / 200000) / (12 * (17 / 10 + 1)) := by
      have hwre_eq : w.re = 17 / 10 := by simp [hw]
      have p1 : ‖w - 1‖ * ‖w‖ ≤ (177 / 100) * (294 / 125) :=
        mul_le_mul h1 h0 (norm_nonneg _) (by norm_num)
      have p2 : ‖w - 1‖ * ‖w‖ * ‖w + 1‖ ≤ (177 / 100) * (294 / 125) * (394 / 125) :=
        mul_le_mul p1 hp (norm_nonneg _) (by norm_num)
      have p3 : ‖w - 1‖ * ‖w‖ * ‖w + 1‖ * (2 : ℝ) ^ (-w.re - 1) ≤
          (177 / 100) * (294 / 125) * (394 / 125) * (30803 / 200000) :=
        mul_le_mul p2 hrpow (Real.rpow_nonneg (by norm_num) _) (by norm_num)
      rw [hwre_eq] at p3 ⊢
      exact div_le_div_of_nonneg_right p3 (by norm_num)
    linarith
  · set w : ℂ := 17 / 10 + (1 + ((3 : ℕ) + 1 / 2) * (1 / 4)) * I
    have hw : w = ((17 / 10 : ℝ) : ℂ) + ((15 / 8 : ℝ) : ℂ) * I := by
      dsimp only [w]; push_cast; ring
    have hwre : 0 < w.re := by simp [hw]
    have hw1 : w ≠ 1 := fun h => by
      have hi := congrArg Complex.im h; simp [hw] at hi
    have hle := LFunctionTrivChar₁_one_em2_N1 hwre hw1
    have ha := two_cpow_half_approx (σ := 17 / 10) (t := 15 / 8)
      (e_val := 30789 / 50000) (c4 := 13391 / 50000) (s4 := -96331 / 100000)
      (e_exp := 7 / 25000) (e_cis := 27 / 100000)
      (by norm_num) (by norm_num)
      (by simpa [show ((17 / 10 : ℝ) - 1) = 7 / 10 by norm_num] using exp_7_10_approx) cis_am4_3
    rw [← hw] at ha
    set a2 : ℂ := ((((1 / 2 : ℝ) * (30789 / 50000) : ℝ) : ℂ) * ((13391 / 50000 : ℂ) + (-96331 / 100000 : ℂ) * I))
    have ha' : ‖(2 : ℂ) ^ (-w) - a2‖ ≤ 11 / 40000 :=
      le_trans (le_of_eq (by dsimp only [a2]; congr 2; push_cast; ring)) (le_trans ha (by norm_num))
    have hm_approx : ‖(w - 1) + (2 + (w - 1) / 2 + w * (w - 1) / 24) * a2‖ ≤ 1783 / 1000 := by
      refine norm_le_of_sq (by norm_num) ?_
      simp [hw, a2, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]; norm_num
    have hc : ‖2 + (w - 1) / 2 + w * (w - 1) / 24‖ ≤ 2519 / 1000 := by
      refine norm_le_of_sq (by norm_num) ?_
      simp [hw, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]; norm_num
    have hmain : ‖(w - 1) + (2 + (w - 1) / 2 + w * (w - 1) / 24) * (2 : ℂ) ^ (-w)‖ ≤
        (1783 / 1000) + (2519 / 1000) * (11 / 40000) := by
      set c := 2 + (w - 1) / 2 + w * (w - 1) / 24
      calc ‖(w - 1) + c * (2 : ℂ) ^ (-w)‖
          = ‖((w - 1) + c * a2) + c * ((2 : ℂ) ^ (-w) - a2)‖ := by ring_nf
        _ ≤ ‖(w - 1) + c * a2‖ + ‖c * ((2 : ℂ) ^ (-w) - a2)‖ := norm_add_le _ _
        _ = ‖(w - 1) + c * a2‖ + ‖c‖ * ‖(2 : ℂ) ^ (-w) - a2‖ := by rw [norm_mul]
        _ ≤ (1783 / 1000) + (2519 / 1000) * (11 / 40000) := by
            have := mul_le_mul hc ha' (norm_nonneg _) (by norm_num); linarith
    have h1 : ‖w - 1‖ ≤ 1001 / 500 := by refine norm_le_of_sq (by norm_num) ?_; simp [hw]; norm_num
    have h0 : ‖w‖ ≤ 2531 / 1000 := by refine norm_le_of_sq (by norm_num) ?_; simp [hw]; norm_num
    have hp : ‖w + 1‖ ≤ 411 / 125 := by refine norm_le_of_sq (by norm_num) ?_; simp [hw]; norm_num
    have hrpow : (2 : ℝ) ^ (-w.re - 1) ≤ 30803 / 200000 := by
      have hwre_eq : w.re = 17 / 10 := by simp [hw]
      rw [hwre_eq]
      have hexp : (2 : ℝ) ^ (-(17 / 10 : ℝ) - 1) = (1 / 4 : ℝ) * Real.exp (-((7 / 10 : ℝ) * Real.log 2)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h14 : (1 / 4 : ℝ) = Real.exp (-(2 : ℝ) * Real.log 2) := by
          rw [show -(2 : ℝ) * Real.log 2 = -((2 : ℕ) * Real.log 2) by norm_num, Real.exp_neg,
            Real.exp_nat_mul, Real.exp_log (by norm_num)]; norm_num
        rw [h14, ← Real.exp_add]; congr 1; ring
      rw [hexp]
      have hexp_le : Real.exp (-((7 / 10 : ℝ) * Real.log 2)) ≤ 30803 / 50000 := by
        linarith [(abs_le.mp exp_7_10_approx).2]
      linarith
    have hdiv : ‖w - 1‖ * ‖w‖ * ‖w + 1‖ * (2 : ℝ) ^ (-w.re - 1) / (12 * (w.re + 1)) ≤
        (1001 / 500) * (2531 / 1000) * (411 / 125) * (30803 / 200000) / (12 * (17 / 10 + 1)) := by
      have hwre_eq : w.re = 17 / 10 := by simp [hw]
      have p1 : ‖w - 1‖ * ‖w‖ ≤ (1001 / 500) * (2531 / 1000) :=
        mul_le_mul h1 h0 (norm_nonneg _) (by norm_num)
      have p2 : ‖w - 1‖ * ‖w‖ * ‖w + 1‖ ≤ (1001 / 500) * (2531 / 1000) * (411 / 125) :=
        mul_le_mul p1 hp (norm_nonneg _) (by norm_num)
      have p3 : ‖w - 1‖ * ‖w‖ * ‖w + 1‖ * (2 : ℝ) ^ (-w.re - 1) ≤
          (1001 / 500) * (2531 / 1000) * (411 / 125) * (30803 / 200000) :=
        mul_le_mul p2 hrpow (Real.rpow_nonneg (by norm_num) _) (by norm_num)
      rw [hwre_eq] at p3 ⊢
      exact div_le_div_of_nonneg_right p3 (by norm_num)
    linarith
