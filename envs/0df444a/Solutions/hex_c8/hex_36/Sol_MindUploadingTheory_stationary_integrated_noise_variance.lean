-- Prove2me | solution 1 for MindUploadingTheory.stationary_integrated_noise_variance
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-13T01:25:52.793848+00:00
-- url     : https://prove2.me/submissions/b1148f8d-a6c0-4d96-9f5e-9ea845b3508c

import Mathlib
open MeasureTheory
open scoped BigOperators

theorem w14_mindup_calc (C : ℝ → ℝ) (hC : Continuous C) (hsym : ∀ u, C (-u) = C u) (T : ℝ) :
    (∫ s in (0:ℝ)..T, ∫ t in (0:ℝ)..T, C (t - s)) = 2 * ∫ s in (0:ℝ)..T, (T - s) * C s := by
  set Φ : ℝ → ℝ := fun u => ∫ x in (0:ℝ)..u, C x with hΦ
  have hΦd : ∀ u, HasDerivAt Φ (C u) u := fun u => (hC.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hΦc : Continuous Φ := continuous_iff_continuousAt.2 (fun u => (hΦd u).continuousAt)
  have hodd : ∀ s, Φ (-s) = - Φ s := by
    intro s
    have h1 := intervalIntegral.integral_comp_neg (a := 0) (b := s) C
    simp only [hsym, neg_zero] at h1
    show (∫ x in (0:ℝ)..(-s), C x) = - ∫ x in (0:ℝ)..s, C x
    rw [h1, intervalIntegral.integral_symm]
  have hinner : ∀ s, (∫ t in (0:ℝ)..T, C (t - s)) = Φ (T - s) + Φ s := by
    intro s
    rw [intervalIntegral.integral_comp_sub_right]
    have h1 := intervalIntegral.integral_interval_sub_left (f := C) (μ := volume) (a := 0)
      (b := T - s) (c := 0 - s) (hC.intervalIntegrable _ _) (hC.intervalIntegrable _ _)
    rw [← h1]
    have h2 := hodd s
    simp only [hΦ, zero_sub] at h2 ⊢
    rw [h2]; ring
  have h1 : (∫ s in (0:ℝ)..T, ∫ t in (0:ℝ)..T, C (t - s)) = 2 * ∫ s in (0:ℝ)..T, Φ s := by
    simp_rw [hinner]
    have hc1 : Continuous fun s => Φ (T - s) := hΦc.comp (continuous_const.sub continuous_id)
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
      (hΦc.intervalIntegrable _ _), intervalIntegral.integral_comp_sub_left]
    simp only [sub_self, sub_zero]
    ring
  have h2 : (∫ s in (0:ℝ)..T, Φ s) = ∫ s in (0:ℝ)..T, (T - s) * C s := by
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := T)
      (u := Φ) (v := fun s => s - T) (u' := C) (v' := fun _ => 1)
      (fun x _ => hΦd x) (fun x _ => by simpa using (hasDerivAt_id x).sub_const T)
      (hC.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
    have h0 : Φ 0 = 0 := by simp [hΦ]
    simp only [mul_one, sub_self, mul_zero, h0, zero_mul, zero_sub] at hibp
    rw [hibp, ← intervalIntegral.integral_neg]
    congr 1; ext s; ring
  rw [h1, h2]

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (xi : ℝ → Omega → ℝ) (C : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hmeas : Measurable (fun w : ℝ × Omega => xi w.1 w.2))
    (hsecond : ∀ t, Integrable (fun w => (xi t w)^2) P)
    (hmean : ∀ t, (∫ w, xi t w ∂P) = 0)
    (hcov : ∀ s t, (∫ w, xi s w * xi t w ∂P) = C (t-s))
    (hC : Continuous C) :
    let I : Omega → ℝ := fun w => ∫ t in (0:ℝ)..T, xi t w
    Integrable I P ∧ Integrable (fun w => (I w)^2) P ∧
    (∫ w, I w ∂P) = 0 ∧
    (∫ w, (I w)^2 ∂P) = 2 * ∫ s in (0:ℝ)..T, (T-s)*C s := by
  intro I
  set μ : Measure ℝ := volume.restrict (Set.Ioc 0 T) with hμ
  have hI : ∀ w, I w = ∫ t, xi t w ∂μ := fun w => intervalIntegral.integral_of_le hT
  have hsym : ∀ u, C (-u) = C u := by
    intro u
    have h1 := hcov u 0
    have h2 := hcov 0 u
    simp only [zero_sub, sub_zero] at h1 h2
    rw [← h1, ← h2]
    congr 1; ext w; ring
  have hsq : ∀ t, ∫ w, (xi t w)^2 ∂P = C 0 := by
    intro t
    have := hcov t t
    simpa [sub_self, pow_two] using this
  have hF2 : Integrable (fun p : ℝ × Omega => (xi p.1 p.2)^2) (μ.prod P) := by
    rw [integrable_prod_iff (hmeas.pow_const 2).aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall (fun t => hsecond t), ?_⟩
    have : (fun t => ∫ w, ‖(xi t w)^2‖ ∂P) = fun _ => C 0 := by
      ext t
      simp only [Real.norm_eq_abs, abs_pow, sq_abs]
      exact hsq t
    simp only [this]
    exact integrable_const _
  have hFint : Integrable (fun p : ℝ × Omega => xi p.1 p.2) (μ.prod P) :=
    ((memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).2 hF2).integrable one_le_two
  have hIint : Integrable I P := by
    have := hFint.integral_prod_right
    refine this.congr (Filter.Eventually.of_forall (fun w => (hI w).symm))
  have hmean' : ∫ w, I w ∂P = 0 := by
    simp only [hI]
    rw [← integral_integral_swap (f := fun t w => xi t w) hFint]
    simp [hmean]
  -- the product kernel
  set G : (ℝ × ℝ) × Omega → ℝ := fun q => xi q.1.1 q.2 * xi q.1.2 q.2 with hG
  have hm1 : Measurable (fun q : (ℝ × ℝ) × Omega => xi q.1.1 q.2) :=
    hmeas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hm2 : Measurable (fun q : (ℝ × ℝ) × Omega => xi q.1.2 q.2) :=
    hmeas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hH1 : Integrable (fun q : (ℝ × ℝ) × Omega => (xi q.1.1 q.2)^2) ((μ.prod μ).prod P) := by
    rw [integrable_prod_iff (hm1.pow_const 2).aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall (fun p => hsecond p.1), ?_⟩
    have : (fun p : ℝ × ℝ => ∫ w, ‖(xi p.1 w)^2‖ ∂P) = fun _ => C 0 := by
      ext p
      simp only [Real.norm_eq_abs, abs_pow, sq_abs]
      exact hsq p.1
    simp only [this]
    exact integrable_const _
  have hH2 : Integrable (fun q : (ℝ × ℝ) × Omega => (xi q.1.2 q.2)^2) ((μ.prod μ).prod P) := by
    rw [integrable_prod_iff (hm2.pow_const 2).aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall (fun p => hsecond p.2), ?_⟩
    have : (fun p : ℝ × ℝ => ∫ w, ‖(xi p.2 w)^2‖ ∂P) = fun _ => C 0 := by
      ext p
      simp only [Real.norm_eq_abs, abs_pow, sq_abs]
      exact hsq p.2
    simp only [this]
    exact integrable_const _
  have hGint : Integrable G ((μ.prod μ).prod P) := by
    refine (hH1.add hH2).mono' (hm1.mul hm2).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun q => ?_))
    simp only [hG, Real.norm_eq_abs, Pi.add_apply, abs_mul]
    nlinarith [sq_nonneg (|xi q.1.1 q.2| - |xi q.1.2 q.2|), sq_abs (xi q.1.1 q.2),
      sq_abs (xi q.1.2 q.2), abs_nonneg (xi q.1.1 q.2), abs_nonneg (xi q.1.2 q.2)]
  have hJ : Integrable (fun w => ∫ p, G (p, w) ∂(μ.prod μ)) P := hGint.integral_prod_right
  have hae : ∀ᵐ w ∂P, (∫ p, G (p, w) ∂(μ.prod μ)) = (I w)^2 := by
    filter_upwards [hGint.prod_left_ae] with w hw
    rw [integral_prod _ hw]
    simp only [hG]
    simp_rw [integral_const_mul, integral_mul_const]
    rw [hI w]; ring
  have hI2 : Integrable (fun w => (I w)^2) P := hJ.congr hae
  refine ⟨hIint, hI2, hmean', ?_⟩
  have hCint : Integrable (fun p : ℝ × ℝ => C (p.2 - p.1)) (μ.prod μ) := by
    have := hGint.integral_prod_left
    refine this.congr (Filter.Eventually.of_forall (fun p => ?_))
    exact hcov p.1 p.2
  calc ∫ w, (I w)^2 ∂P = ∫ w, ∫ p, G (p, w) ∂(μ.prod μ) ∂P :=
        integral_congr_ae (hae.mono (fun w hw => hw.symm))
    _ = ∫ p, ∫ w, G (p, w) ∂P ∂(μ.prod μ) :=
        (integral_integral_swap (f := fun p w => G (p, w)) hGint).symm
    _ = ∫ p, C (p.2 - p.1) ∂(μ.prod μ) := by
        refine integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_))
        exact hcov p.1 p.2
    _ = ∫ s, ∫ t, C (t - s) ∂μ ∂μ := integral_prod _ hCint
    _ = ∫ s in (0:ℝ)..T, ∫ t in (0:ℝ)..T, C (t - s) := by
        rw [intervalIntegral.integral_of_le hT]
        simp_rw [intervalIntegral.integral_of_le hT]
        rfl
    _ = 2 * ∫ s in (0:ℝ)..T, (T-s)*C s := w14_mindup_calc C hC hsym T
