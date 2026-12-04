-- Prove2me | solution 1 for HoltzRH.landau_lemma
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-04T19:04:12.3956+00:00
-- url     : https://prove2.me/submissions/6bf532f0-e042-489e-ba97-5643b9fd8aa3

import Mathlib

namespace LandauAux
open MeasureTheory Set Filter Topology

/-- Hypothesis: `‖B t‖ * t^(-σ)` integrable on `(1,∞)` for every `σ > σ0`. -/
def Hyp (B : ℝ → ℂ) (σ0 : ℝ) : Prop :=
  ∀ σ : ℝ, σ0 < σ → IntegrableOn (fun t : ℝ => ‖B t‖ * t ^ (-σ)) (Ioi 1)

lemma log_mul_rpow_le {t ε : ℝ} (ht : 1 < t) (hε : 0 < ε) (σ : ℝ) :
    Real.log t * t ^ (-σ) ≤ t ^ (-(σ - ε)) * (1 / ε) := by
  have ht0 : 0 < t := by linarith
  have h1 : Real.log t ≤ t ^ ε / ε := Real.log_le_rpow_div ht0.le hε
  have h2 : t ^ (-(σ - ε)) = t ^ ε * t ^ (-σ) := by
    rw [← Real.rpow_add ht0]; ring_nf
  rw [h2]
  have h3 : 0 < t ^ (-σ) := Real.rpow_pos_of_pos ht0 _
  calc Real.log t * t ^ (-σ) ≤ (t ^ ε / ε) * t ^ (-σ) := by gcongr
    _ = t ^ ε * t ^ (-σ) * (1 / ε) := by ring

lemma hyp_log {B : ℝ → ℂ} (hB : Measurable B) {σ0 : ℝ} (h : Hyp B σ0) :
    Hyp (fun t => B t * (-(Real.log t : ℂ))) σ0 := by
  intro σ hσ
  set ε := (σ - σ0) / 2 with hε
  have εpos : 0 < ε := by rw [hε]; linarith
  have hint := (h (σ - ε) (by rw [hε]; linarith)).mul_const (1 / ε)
  refine hint.mono' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := ht
    have ht0 : 0 < t := by linarith
    have hlog : 0 ≤ Real.log t := Real.log_nonneg ht1.le
    have hp : 0 ≤ t ^ (-σ) := (Real.rpow_pos_of_pos ht0 _).le
    rw [norm_mul, norm_norm, Real.norm_of_nonneg hp, norm_mul, norm_neg,
      Complex.norm_real, Real.norm_of_nonneg hlog]
    have := log_mul_rpow_le ht1 εpos σ
    calc ‖B t‖ * Real.log t * t ^ (-σ) = ‖B t‖ * (Real.log t * t ^ (-σ)) := by ring
      _ ≤ ‖B t‖ * (t ^ (-(σ - ε)) * (1 / ε)) := by gcongr
      _ = ‖B t‖ * t ^ (-(σ - ε)) * (1 / ε) := by ring

lemma integrable_at {B : ℝ → ℂ} (hB : Measurable B) {σ0 : ℝ} (h : Hyp B σ0) {z : ℂ}
    (hz : σ0 < z.re) : IntegrableOn (fun t : ℝ => B t * (t : ℂ) ^ (-z)) (Ioi 1) := by
  refine (h z.re hz).mono' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := by have : (1:ℝ) < t := ht; linarith
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    simp

lemma hasDerivAt_mellin {B : ℝ → ℂ} (hB : Measurable B) {σ0 : ℝ} (h : Hyp B σ0) {z0 : ℂ}
    (hz0 : σ0 < z0.re) :
    HasDerivAt (fun z : ℂ => ∫ t in Ioi (1 : ℝ), B t * (t : ℂ) ^ (-z))
      (∫ t in Ioi (1 : ℝ), B t * (-(Real.log t : ℂ)) * (t : ℂ) ^ (-z0)) z0 := by
  set ε := (z0.re - σ0) / 2 with hε
  have εpos : 0 < ε := by rw [hε]; linarith
  have hball : ∀ x ∈ Metric.ball z0 ε, σ0 + ε < x.re := by
    intro x hx
    have h1 : |x.re - z0.re| < ε := by
      calc |x.re - z0.re| = |(x - z0).re| := by simp
        _ ≤ ‖x - z0‖ := Complex.abs_re_le_norm _
        _ < ε := by simpa [dist_eq_norm] using hx
    have := (abs_lt.mp h1).1
    rw [hε] at this ⊢; linarith
  have hbint := ((h (σ0 + ε / 2) (by linarith)).mul_const (2 / ε))
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (1:ℝ)))
    (F := fun z t => B t * (t : ℂ) ^ (-z))
    (F' := fun z t => B t * (-(Real.log t : ℂ)) * (t : ℂ) ^ (-z))
    (bound := fun t => ‖B t‖ * t ^ (-(σ0 + ε / 2)) * (2 / ε))
    (Metric.ball_mem_nhds z0 εpos)
    (Eventually.of_forall fun z => by
      refine Measurable.aestronglyMeasurable ?_
      fun_prop)
    (integrable_at hB h hz0)
    (by
      refine Measurable.aestronglyMeasurable ?_
      fun_prop)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      intro x hx
      have ht1 : 1 < t := ht
      have ht0 : 0 < t := by linarith
      have hlog : 0 ≤ Real.log t := Real.log_nonneg ht1.le
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog,
        Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      have hre : (-x).re = -x.re := by simp
      rw [hre]
      have hx' := hball x hx
      have hmono : t ^ (-x.re) ≤ t ^ (-(σ0 + ε)) :=
        Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
      have h2 := log_mul_rpow_le ht1 (half_pos εpos) (σ0 + ε)
      have h3 : σ0 + ε - ε / 2 = σ0 + ε / 2 := by ring
      rw [h3] at h2
      calc ‖B t‖ * Real.log t * t ^ (-x.re) = ‖B t‖ * (Real.log t * t ^ (-x.re)) := by ring
        _ ≤ ‖B t‖ * (Real.log t * t ^ (-(σ0 + ε))) := by gcongr
        _ ≤ ‖B t‖ * (t ^ (-(σ0 + ε / 2)) * (1 / (ε / 2))) := by gcongr
        _ = ‖B t‖ * t ^ (-(σ0 + ε / 2)) * (2 / ε) := by field_simp)
    hbint
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      intro x _
      have ht0 : 0 < t := by have : (1:ℝ) < t := ht; linarith
      have hd : HasDerivAt (fun z : ℂ => (t : ℂ) ^ (-z))
          ((t : ℂ) ^ (-x) * Complex.log t * (-1)) x := by
        have := (hasDerivAt_neg x).const_cpow (c := (t : ℂ))
          (Or.inl (by exact_mod_cast ht0.ne'))
        simpa using this
      have := hd.const_mul (B t)
      have e : B t * (-(Real.log t : ℂ)) * (t : ℂ) ^ (-x)
          = B t * ((t : ℂ) ^ (-x) * Complex.log t * -1) := by
        rw [← Complex.ofReal_log ht0.le]; ring
      rw [e]; exact this)
  exact key.2

end LandauAux

namespace LandauAux
open MeasureTheory Set Filter Topology Nat

/-- `B_n(t) = A(t) (-log t)^n`. -/
noncomputable def Bn (A : ℝ → ℝ) (n : ℕ) : ℝ → ℂ := fun t => (A t : ℂ) * (-(Real.log t : ℂ)) ^ n

noncomputable def Fn (A : ℝ → ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  ∫ t in Ioi (1 : ℝ), Bn A n t * (t : ℂ) ^ (-z)

lemma Bn_succ (A : ℝ → ℝ) (n : ℕ) :
    Bn A (n + 1) = fun t => Bn A n t * (-(Real.log t : ℂ)) := by
  funext t; simp [Bn, pow_succ, mul_assoc]

lemma Bn_meas {A : ℝ → ℝ} (hm : Measurable A) (n : ℕ) : Measurable (Bn A n) := by
  unfold Bn; fun_prop

lemma hyp_Bn {A : ℝ → ℝ} (hm : Measurable A) {σ0 : ℝ} (h : Hyp (Bn A 0) σ0) :
    ∀ n, Hyp (Bn A n) σ0 := by
  intro n
  induction n with
  | zero => exact h
  | succ n ih => rw [Bn_succ]; exact hyp_log (Bn_meas hm n) ih

lemma Fn_zero (A : ℝ → ℝ) :
    Fn A 0 = fun z : ℂ => ∫ t in Ioi (1 : ℝ), (A t : ℂ) * (t : ℂ) ^ (-z) := by
  funext z; simp [Fn, Bn]

lemma iteratedDeriv_Fn {A : ℝ → ℝ} (hm : Measurable A) {σ0 : ℝ} (h : Hyp (Bn A 0) σ0) :
    ∀ n, ∀ z : ℂ, σ0 < z.re → iteratedDeriv n (Fn A 0) z = Fn A n z := by
  intro n
  induction n with
  | zero => intro z _; simp
  | succ n ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    have hopen : IsOpen {w : ℂ | σ0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have heq : iteratedDeriv n (Fn A 0) =ᶠ[𝓝 z] Fn A n := by
      filter_upwards [hopen.mem_nhds hz] with w hw using ih w hw
    have hd := hasDerivAt_mellin (Bn_meas hm n) (hyp_Bn hm h n) hz
    rw [heq.deriv_eq]
    refine hd.deriv.trans ?_
    simp only [Fn, Bn_succ]

lemma mono_int {A : ℝ → ℝ} (hm : Measurable A) {σ σ' : ℝ}
    (h : IntegrableOn (fun t : ℝ => A t * t ^ (-σ)) (Ioi 1)) (hle : σ ≤ σ') :
    IntegrableOn (fun t : ℝ => A t * t ^ (-σ')) (Ioi 1) := by
  refine h.norm.mono' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := ht
    have ht0 : 0 < t := by linarith
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_pos_of_pos ht0 _).le,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos ht0 _).le]
    gcongr
    all_goals exact ht1.le

lemma hyp0 {A : ℝ → ℝ} {σ0 : ℝ}
    (h : ∀ σ : ℝ, σ0 < σ → IntegrableOn (fun t : ℝ => A t * t ^ (-σ)) (Ioi 1)) :
    Hyp (Bn A 0) σ0 := by
  intro σ hσ
  refine IntegrableOn.congr_fun (h σ hσ).norm (fun t ht => ?_) measurableSet_Ioi
  have ht0 : 0 < t := by have : (1:ℝ) < t := ht; linarith
  simp [Bn, Real.norm_of_nonneg (Real.rpow_pos_of_pos ht0 _).le]

theorem part1 (A : ℝ → ℝ) (hm : Measurable A) :
    ∀ s : ℂ, (∃ σ : ℝ, σ < s.re ∧ IntegrableOn (fun t : ℝ => A t * t ^ (-σ)) (Ioi 1)) →
        AnalyticAt ℂ (fun z : ℂ => ∫ t in Ioi (1 : ℝ), (A t : ℂ) * (t : ℂ) ^ (-z)) s := by
  rintro s ⟨σ, hσ, hint⟩
  have hH : Hyp (Bn A 0) σ := hyp0 (fun σ' hσ' => mono_int hm hint hσ'.le)
  have hD : DifferentiableOn ℂ (Fn A 0) {z : ℂ | σ < z.re} := fun z hz =>
    (hasDerivAt_mellin (Bn_meas hm 0) hH hz).differentiableAt.differentiableWithinAt
  have := hD.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hσ)
  rwa [Fn_zero] at this

theorem part2 (A : ℝ → ℝ) (hm : Measurable A) (hpos : ∀ t : ℝ, 1 < t → 0 ≤ A t) :
    ∀ σc : ℝ, IsGLB {σ : ℝ | IntegrableOn (fun t : ℝ => A t * t ^ (-σ)) (Ioi 1)} σc →
      ¬ ∃ h : ℂ → ℂ, AnalyticAt ℂ h σc ∧
        ∀ᶠ z in 𝓝 (σc : ℂ), σc < z.re → h z = ∫ t in Ioi (1 : ℝ), (A t : ℂ) * (t : ℂ) ^ (-z) := by
  intro σc hglb
  rintro ⟨h, hh, hev⟩
  have hright : ∀ σ : ℝ, σc < σ → IntegrableOn (fun t : ℝ => A t * t ^ (-σ)) (Ioi 1) := by
    intro σ hσ
    have hnot : σ ∉ lowerBounds {σ : ℝ | IntegrableOn (fun t : ℝ => A t * t ^ (-σ)) (Ioi 1)} :=
      fun hl => absurd (hglb.2 hl) (not_le.mpr hσ)
    simp only [lowerBounds, Set.mem_ofPred_eq, not_forall] at hnot
    obtain ⟨x, hx, hlt⟩ := hnot
    exact mono_int hm hx (le_of_lt (not_le.mp hlt))
  have hH : Hyp (Bn A 0) σc := hyp0 hright
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hh.eventually_analyticAt.and hev)
  set δ : ℝ := r / 3 with hδ
  have δpos : 0 < δ := by rw [hδ]; linarith
  set a : ℝ := σc + δ with ha
  set ρ : ℝ := 3 * δ / 2 with hρ
  have hdist : ∀ z : ℂ, dist z (a : ℂ) < 2 * δ → z ∈ Metric.ball (σc : ℂ) r := by
    intro z hz
    rw [Metric.mem_ball]
    have h1 : dist (a : ℂ) (σc : ℂ) = δ := by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ha]
      simp [abs_of_pos δpos]
    calc dist z σc ≤ dist z a + dist (a : ℂ) σc := dist_triangle _ _ _
      _ < 2 * δ + δ := by rw [h1]; linarith
      _ = r := by rw [hδ]; ring
  have hdiff : DifferentiableOn ℂ h (Metric.ball (a : ℂ) (2 * δ)) := by
    intro z hz
    exact (hball z (hdist z hz)).1.differentiableAt.differentiableWithinAt
  have heq : h =ᶠ[𝓝 (a : ℂ)] Fn A 0 := by
    filter_upwards [Metric.ball_mem_nhds (a : ℂ) δpos] with z hz
    have hz2 : dist z (a : ℂ) < 2 * δ := by rw [Metric.mem_ball] at hz; linarith
    have hre : σc < z.re := by
      rw [Metric.mem_ball, Complex.dist_eq] at hz
      have h1 : |(z - a).re| ≤ ‖z - a‖ := Complex.abs_re_le_norm _
      have h2 : (z - a).re = z.re - a := by simp
      rw [h2] at h1
      have := (abs_lt.mp (lt_of_le_of_lt h1 hz)).1
      rw [ha] at this; linarith
    rw [(hball z (hdist z hz2)).2 hre, Fn_zero]
  have hzmem : ((a : ℂ) - ρ) ∈ Metric.ball (a : ℂ) (2 * δ) := by
    rw [Metric.mem_ball, Complex.dist_eq]
    simp only [sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by rw [hρ]; linarith)]; rw [hρ]; linarith
  have hs := Complex.hasSum_taylorSeries_on_ball hdiff hzmem
  -- the real terms
  set g : ℕ → ℝ → ℝ := fun n t => A t * t ^ (-a) * ((ρ * Real.log t) ^ n / n !) with hg
  set I : ℕ → ℝ := fun n => ∫ t in Ioi (1 : ℝ), g n t with hI
  have hare : σc < ((a : ℂ)).re := by simp [ha]; linarith
  have hterm : ∀ n : ℕ, (n ! : ℂ)⁻¹ • ((a : ℂ) - ρ - a) ^ n • iteratedDeriv n h a = ((I n : ℝ) : ℂ) := by
    intro n
    rw [heq.iteratedDeriv_eq n, iteratedDeriv_Fn hm hH n a hare, Fn, smul_eq_mul, smul_eq_mul,
      ← integral_const_mul, ← integral_const_mul]
    show _ = ((∫ t in Ioi (1 : ℝ), g n t : ℝ) : ℂ)
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : 0 < t := by have : (1:ℝ) < t := ht; linarith
    have hc : (t : ℂ) ^ (-(a : ℂ)) = ((t ^ (-a) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow ht0.le]; push_cast; ring_nf
    rw [hc]
    simp only [hg, Bn]
    push_cast
    have hp : (-(ρ : ℂ)) ^ n * (-(Real.log t : ℂ)) ^ n = ((ρ : ℂ) * (Real.log t : ℂ)) ^ n := by
      rw [← mul_pow, neg_mul_neg]
    rw [show (a : ℂ) - ρ - a = -(ρ : ℂ) by ring, div_eq_mul_inv]
    linear_combination ((A t : ℂ) * ((t ^ (-a) : ℝ) : ℂ) * (n ! : ℂ)⁻¹) * hp
  have hs2 : HasSum (fun n => ((I n : ℝ) : ℂ)) (h ((a : ℂ) - ρ)) := by
    have e : (fun n => ((I n : ℝ) : ℂ))
        = fun n : ℕ => (n ! : ℂ)⁻¹ • ((a : ℂ) - ρ - a) ^ n • iteratedDeriv n h a :=
      funext fun n => (hterm n).symm
    rw [e]; exact hs
  have hsR : Summable I := by
    have := Complex.hasSum_re hs2
    simp only [Complex.ofReal_re] at this
    exact this.summable
  -- pointwise facts
  have g_nonneg : ∀ n, ∀ t ∈ Ioi (1 : ℝ), 0 ≤ g n t := by
    intro n t ht
    have ht1 : 1 < t := ht
    have ht0 : 0 < t := by linarith
    have := hpos t ht1
    have hl := Real.log_nonneg ht1.le
    have hρ0 : 0 ≤ ρ := by rw [hρ]; linarith
    simp only [hg]
    have : 0 ≤ t ^ (-a) := (Real.rpow_pos_of_pos ht0 _).le
    positivity
  have g_meas : ∀ n, Measurable (g n) := by intro n; simp only [hg]; fun_prop
  have g_int : ∀ n, IntegrableOn (g n) (Ioi 1) := by
    intro n
    have := ((hyp_Bn hm hH n) a (by rw [ha]; linarith)).const_mul (ρ ^ n / n !)
    refine IntegrableOn.congr_fun this (fun t ht => ?_) measurableSet_Ioi
    have ht1 : 1 < t := ht
    have hl := Real.log_nonneg ht1.le
    simp only [hg, Bn, norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hpos t ht1), abs_of_nonneg hl]
    ring
  have I_nonneg : ∀ n, 0 ≤ I n := fun n => setIntegral_nonneg measurableSet_Ioi (g_nonneg n)
  have hsum : ∀ t ∈ Ioi (1 : ℝ), HasSum (fun n => g n t) (A t * t ^ (-(a - ρ))) := by
    intro t ht
    have ht0 : 0 < t := by have : (1:ℝ) < t := ht; linarith
    have he := NormedSpace.expSeries_div_hasSum_exp (ρ * Real.log t)
    rw [← congrFun Real.exp_eq_exp_ℝ] at he
    have := he.mul_left (A t * t ^ (-a))
    have e : A t * t ^ (-(a - ρ)) = A t * t ^ (-a) * Real.exp (ρ * Real.log t) := by
      rw [mul_assoc, mul_comm ρ (Real.log t), ← Real.rpow_def_of_pos ht0, ← Real.rpow_add ht0]
      congr 2; ring
    rw [e]; exact this
  -- integrability at a - ρ
  have hint : IntegrableOn (fun t : ℝ => A t * t ^ (-(a - ρ))) (Ioi 1) := by
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))] (fun t : ℝ => A t * t ^ (-(a - ρ))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (hsum t ht).nonneg (fun n => g_nonneg n t ht)
    refine ⟨Measurable.aestronglyMeasurable (by fun_prop), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn]
    calc ∫⁻ t in Ioi 1, ENNReal.ofReal (A t * t ^ (-(a - ρ)))
        = ∫⁻ t in Ioi 1, ∑' n, ENNReal.ofReal (g n t) := by
          refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => g_nonneg n t ht) (hsum t ht).summable,
            (hsum t ht).tsum_eq]
      _ = ∑' n, ∫⁻ t in Ioi 1, ENNReal.ofReal (g n t) :=
          lintegral_tsum (fun n => (g_meas n).ennreal_ofReal.aemeasurable)
      _ = ∑' n, ENNReal.ofReal (I n) := by
          congr 1; funext n
          rw [hI, ofReal_integral_eq_lintegral_ofReal (g_int n)]
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact g_nonneg n t ht
      _ = ENNReal.ofReal (∑' n, I n) := (ENNReal.ofReal_tsum_of_nonneg I_nonneg hsR).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hlb := hglb.1 hint
  rw [ha, hρ] at hlb
  linarith

end LandauAux

namespace HoltzRH
open MeasureTheory Set Filter Topology

theorem _root_.solution (A : ℝ → ℝ) (hm : Measurable A) (hpos : ∀ t : ℝ, 1 < t → 0 ≤ A t) :
    (∀ s : ℂ, (∃ σ : ℝ, σ < s.re ∧ IntegrableOn (fun t : ℝ => A t * t ^ (-σ)) (Ioi 1)) →
        AnalyticAt ℂ (fun z : ℂ => ∫ t in Ioi (1 : ℝ), (A t : ℂ) * (t : ℂ) ^ (-z)) s) ∧
    ∀ σc : ℝ, IsGLB {σ : ℝ | IntegrableOn (fun t : ℝ => A t * t ^ (-σ)) (Ioi 1)} σc →
      ¬ ∃ h : ℂ → ℂ, AnalyticAt ℂ h σc ∧
        ∀ᶠ z in 𝓝 (σc : ℂ), σc < z.re → h z = ∫ t in Ioi (1 : ℝ), (A t : ℂ) * (t : ℂ) ^ (-z) :=
  ⟨LandauAux.part1 A hm, LandauAux.part2 A hm hpos⟩

end HoltzRH
