-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_weighted_dominated_continuous_test
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:33:37.268145+00:00
-- url     : https://prove2.me/submissions/47ae3a86-7603-4a04-9525-a43345a3a529

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_d4.hex_36.Thm_AvramDividend_Classical_avram_locmoll_quadratic_weighted_continuous_test
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
/-- Extend bounded-test convergence by cutting off near zero and controlling the envelope error. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (H G : ℝ → ℝ) (hH : ContinuousOn H (Ioi 0))
    (hG : ContinuousOn G (Ioi 0))
    (hdom : ∀ u > 0, |H u| ≤ G u)
    (hbounded : ∀ a > 0, ∃ M : ℝ, ∀ u ≥ a, G u ≤ M)
    (hsource : ∀ h : ℝ, Integrable (fun ω =>
      (Real.exp (X.X h.toNNReal ω)-1)^2 * G (Real.exp (X.X h.toNNReal ω))) P)
    (hjump : IntegrableOn (fun z => (Real.exp z-1)^2 * G (Real.exp z)) (Iio 0) X.ν)
    (hlimit : Tendsto (fun h : ℝ => (∫ ω, (Real.exp (X.X h.toNNReal ω)-1)^2 *
      G (Real.exp (X.X h.toNNReal ω)) ∂P) / h)
      (𝓝[>] (0 : ℝ)) (𝓝 (X.σ^2 * G 1 +
        ∫ z in Iio (0 : ℝ), (Real.exp z-1)^2 * G (Real.exp z) ∂X.ν))) :
    Tendsto (fun h : ℝ => (∫ ω, (Real.exp (X.X h.toNNReal ω)-1)^2 *
      H (Real.exp (X.X h.toNNReal ω)) ∂P) / h)
      (𝓝[>] (0 : ℝ)) (𝓝 (X.σ^2 * H 1 +
        ∫ z in Iio (0 : ℝ), (Real.exp z-1)^2 * H (Real.exp z) ∂X.ν)) := by
  let l := 𝓝[>] (0 : ℝ)
  let V (h : ℝ) (ω : Ω) := Real.exp (X.X h.toNNReal ω)
  let W (u : ℝ) := (u-1)^2
  let A (K : ℝ → ℝ) (h : ℝ) := (∫ ω, W (V h ω)*K (V h ω) ∂P)/h
  let B (K : ℝ → ℝ) := X.σ^2*K 1 +
    ∫ z in Iio (0 : ℝ), W (Real.exp z)*K (Real.exp z) ∂X.ν
  let a (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  let χ (n : ℕ) (u : ℝ) := min 1 (max 0 (u/a n-1))
  let cut (n : ℕ) (K : ℝ → ℝ) (u : ℝ) := χ n u*K (max u (a n))
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have hχ (n : ℕ) (u : ℝ) : 0 ≤ χ n u ∧ χ n u ≤ 1 := by
    exact ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  have hc (n : ℕ) : Continuous (χ n) := by dsimp [χ]; fun_prop
  have hEq (n : ℕ) (K : ℝ → ℝ) (u : ℝ) : cut n K u = χ n u*K u := by
    by_cases h : u ≤ a n
    · have hh : u/a n-1 ≤ 0 := by
        linarith [(div_le_iff₀ (ha n)).2 (by simpa only [one_mul] using h : u ≤ 1 * a n)]
      simp [cut,χ,max_eq_left hh]
    · simp [cut,max_eq_left (le_of_not_ge h)]
  have hKcont (n : ℕ) (K : ℝ → ℝ) (hK : ContinuousOn K (Ioi 0)) :
      Continuous (cut n K) := by
    apply (hc n).mul
    apply hK.comp_continuous (continuous_id.max continuous_const)
    intro u
    exact (ha n).trans_le (le_max_right _ _)
  have hGn (n : ℕ) (u : ℝ) : 0 ≤ G (max u (a n)) :=
    (abs_nonneg _).trans (hdom _ ((ha n).trans_le (le_max_right _ _)))
  have hGdom (u : ℝ) (hu : 0 < u) : 0 ≤ G u := (abs_nonneg _).trans (hdom u hu)
  have hCutBound (n : ℕ) : ∃ M : ℝ,
      (∀ u ≥ 0, |cut n H u| ≤ M) ∧ (∀ u ≥ 0, |cut n G u| ≤ M) := by
    obtain ⟨M,hM⟩ := hbounded (a n) (ha n)
    refine ⟨M,?_,?_⟩
    · intro u hu
      rw [show cut n H u = χ n u*H (max u (a n)) from rfl,
        abs_mul,abs_of_nonneg (hχ n u).1]
      calc
        _ ≤ 1*G (max u (a n)) := mul_le_mul (hχ n u).2
          (hdom _ ((ha n).trans_le (le_max_right _ _))) (abs_nonneg _) zero_le_one
        _ ≤ M := by simpa using hM _ (le_max_right u (a n))
    · intro u hu
      rw [show cut n G u = χ n u*G (max u (a n)) from rfl,
        abs_mul,abs_of_nonneg (hχ n u).1,abs_of_nonneg (hGn n u)]
      calc
        _ ≤ 1*G (max u (a n)) := mul_le_mul_of_nonneg_right (hχ n u).2 (hGn n u)
        _ ≤ M := by simpa using hM _ (le_max_right u (a n))
  have hlim (n : ℕ) : Tendsto (A (cut n H)) l (𝓝 (B (cut n H))) ∧
      Tendsto (A (cut n G)) l (𝓝 (B (cut n G))) := by
    obtain ⟨M,hM,hM'⟩ := hCutBound n
    exact ⟨avram_locmoll_quadratic_weighted_continuous_test X _ (hKcont n H hH) M hM,
      avram_locmoll_quadratic_weighted_continuous_test X _ (hKcont n G hG) M hM'⟩
  have hmeas (K : ℝ → ℝ) (hK : ContinuousOn K (Ioi 0)) :
      Measurable (fun z : ℝ => K (Real.exp z)) :=
    (hK.comp_continuous Real.continuous_exp (fun z => Real.exp_pos z)).measurable
  have hVm (h : ℝ) : Measurable (X.X h.toNNReal) :=
    (X.adapted _).mono (𝓕.le _) le_rfl
  have hI (h : ℝ) : Integrable (fun ω => W (V h ω)*H (V h ω)) P := by
    apply (hsource h).mono'
    · exact (((Real.continuous_exp.measurable.comp (hVm h)).sub measurable_const).pow_const 2
        |>.mul ((hmeas H hH).comp (hVm h))).aestronglyMeasurable
    · filter_upwards with ω
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hdom _ (Real.exp_pos _)) (sq_nonneg _)
  have hJI : IntegrableOn (fun z => W (Real.exp z)*H (Real.exp z)) (Iio 0) X.ν := by
    apply hjump.mono'
    · exact (((Real.continuous_exp.measurable.sub measurable_const).pow_const 2).mul
        (hmeas H hH)).aestronglyMeasurable
    · filter_upwards with z
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hdom _ (Real.exp_pos _)) (sq_nonneg _)
  have hcutI (n : ℕ) (K : ℝ → ℝ) (hK : ContinuousOn K (Ioi 0))
      (hb : ∀ u > 0, |K u| ≤ G u) (h : ℝ) :
      Integrable (fun ω => W (V h ω)*cut n K (V h ω)) P := by
    apply (hsource h).mono'
    · exact (((Real.continuous_exp.measurable.comp (hVm h)).sub measurable_const).pow_const 2
        |>.mul ((hKcont n K hK).measurable.comp
          (Real.continuous_exp.measurable.comp (hVm h)))).aestronglyMeasurable
    · filter_upwards with ω
      rw [Real.norm_eq_abs,hEq,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (hχ n _).1]
      have hpos : 0 < V h ω := Real.exp_pos _
      have hle : χ n (V h ω) * |K (V h ω)| ≤ G (V h ω) := by
        calc
          _ ≤ 1 * G (V h ω) := mul_le_mul (hχ n (V h ω)).2
            (hb (V h ω) hpos) (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
      exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)
  have hcutJI (n : ℕ) (K : ℝ → ℝ) (hK : ContinuousOn K (Ioi 0))
      (hb : ∀ u > 0, |K u| ≤ G u) :
      IntegrableOn (fun z => W (Real.exp z)*cut n K (Real.exp z)) (Iio 0) X.ν := by
    apply hjump.mono'
    · exact (((Real.continuous_exp.measurable.sub measurable_const).pow_const 2).mul
        ((hKcont n K hK).measurable.comp Real.measurable_exp)).aestronglyMeasurable
    · filter_upwards with z
      rw [Real.norm_eq_abs,hEq,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (hχ n _).1]
      have hle : χ n (Real.exp z) * |K (Real.exp z)| ≤ G (Real.exp z) := by
        calc
          _ ≤ 1 * G (Real.exp z) := mul_le_mul (hχ n (Real.exp z)).2
            (hb (Real.exp z) (Real.exp_pos z)) (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
      exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)
  have hbG (u : ℝ) (hu : 0 < u) : |G u| ≤ G u := by rw [abs_of_nonneg (hGdom u hu)]
  have herr (n : ℕ) (h : ℝ) (hh : 0 < h) :
      |A H h-A (cut n H) h| ≤ A G h-A (cut n G) h := by
    dsimp [A]
    rw [← sub_div, ← sub_div,← integral_sub (hI h) (hcutI n H hH hdom h),
      ← integral_sub (hsource h) (hcutI n G hG hbG h),abs_div,abs_of_pos hh]
    apply (div_le_div_iff_of_pos_right hh).2
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le ((hsource h).sub (hcutI n G hG hbG h))
    filter_upwards with ω
    change ‖W (V h ω)*H (V h ω)-W (V h ω)*cut n H (V h ω)‖ ≤
      W (V h ω)*G (V h ω)-W (V h ω)*cut n G (V h ω)
    simp only [Real.norm_eq_abs,hEq]
    rw [← mul_sub,← mul_sub,abs_mul,
      abs_of_nonneg (sq_nonneg _)]
    rw [show H (V h ω)-χ n (V h ω)*H (V h ω) =
      (1-χ n (V h ω))*H (V h ω) by ring,
      show G (V h ω)-χ n (V h ω)*G (V h ω) =
      (1-χ n (V h ω))*G (V h ω) by ring,abs_mul,
      abs_of_nonneg (sub_nonneg.mpr (hχ n _).2)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hdom _ (Real.exp_pos _)) (sub_nonneg.mpr (hχ n _).2))
      (sq_nonneg _)
  have hχlim (u : ℝ) (hu : 0 < u) : Tendsto (fun n => χ n u) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    obtain ⟨N,hN⟩ := exists_nat_gt (2/u)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (2/u) < (n:ℝ)+1 := by
      have hcast : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
      linarith
    have hprod := (div_lt_iff₀ hu).1 hn'
    have hdiv : 2 ≤ u/a n := by
      dsimp [a]
      rw [div_div_eq_mul_div]
      simp only [div_one]
      nlinarith
    have hge : 1 ≤ u/a n-1 := by linarith
    simp [χ,max_eq_right (by linarith : 0 ≤ u/a n-1),min_eq_left hge]
  have hBlim (K : ℝ → ℝ) (hK : ContinuousOn K (Ioi 0))
      (hb : ∀ u > 0, |K u| ≤ G u) : Tendsto (fun n => B (cut n K)) atTop (𝓝 (B K)) := by
    have ha1 : Tendsto (fun n => cut n K 1) atTop (𝓝 (K 1)) := by
      simpa only [hEq,one_mul] using (hχlim 1 zero_lt_one).mul_const (K 1)
    have hJ := tendsto_integral_filter_of_dominated_convergence
      (μ := X.ν.restrict (Iio (0:ℝ))) (fun z => W (Real.exp z)*G (Real.exp z))
      (Eventually.of_forall (fun n => (hcutJI n K hK hb).aestronglyMeasurable))
      (Eventually.of_forall (fun n => by
        filter_upwards with z
        rw [Real.norm_eq_abs,hEq,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _),
          abs_of_nonneg (hχ n _).1]
        have hle : χ n (Real.exp z) * |K (Real.exp z)| ≤ G (Real.exp z) := by
          calc
            _ ≤ 1 * G (Real.exp z) := mul_le_mul (hχ n (Real.exp z)).2
              (hb (Real.exp z) (Real.exp_pos z)) (abs_nonneg _) zero_le_one
            _ = _ := one_mul _
        exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)))
      hjump (Eventually.of_forall (fun z => by
        simpa only [hEq,one_mul] using
          ((hχlim (Real.exp z) (Real.exp_pos z)).mul_const (K (Real.exp z))).const_mul
            (W (Real.exp z))))
    exact (ha1.const_mul (X.σ^2)).add hJ
  have hGlim : Tendsto (A G) l (𝓝 (B G)) := hlimit
  change Tendsto (A H) l (𝓝 (B H))
  rw [Metric.tendsto_nhds] at *
  intro ε hε
  obtain ⟨n, hnH, hnG⟩ : ∃ n : ℕ,
      dist (B (cut n H)) (B H) < ε/4 ∧
      dist (B (cut n G)) (B G) < ε/4 := by
    have h1 := Metric.tendsto_nhds.mp (hBlim H hH hdom) (ε/4) (by positivity)
    have h2 := Metric.tendsto_nhds.mp (hBlim G hG hbG) (ε/4) (by positivity)
    exact (h1.and h2).exists
  filter_upwards [self_mem_nhdsWithin,hGlim (ε/8) (by positivity),
    Metric.tendsto_nhds.mp (hlim n).1 (ε/4) (by positivity),Metric.tendsto_nhds.mp (hlim n).2 (ε/8) (by positivity)]
      with h hh hG' hHn hGn'
  rw [Real.dist_eq] at hnH hnG hG' hHn hGn' ⊢
  have he := herr n h hh
  have h1 := le_abs_self (A G h-B G)
  have h2 := neg_le_abs (A (cut n G) h-B (cut n G))
  have h3 := neg_le_abs (B (cut n G)-B G)
  have h4 : |A H h-A (cut n H) h| < ε/2 := by linarith
  have h5 := abs_add_le (A H h-A (cut n H) h) (A (cut n H) h-B (cut n H))
  have h6 := abs_add_le (A H h-A (cut n H) h+A (cut n H) h-B (cut n H))
    (B (cut n H)-B H)
  rw [show A H h-A (cut n H) h+A (cut n H) h-B (cut n H) = A H h-B (cut n H) by ring] at h6
  rw [show A H h-B (cut n H)+(B (cut n H)-B H) = A H h-B H by ring] at h6
  rw [show A H h-A (cut n H) h+(A (cut n H) h-B (cut n H)) = A H h-B (cut n H) by ring] at h5
  linarith
