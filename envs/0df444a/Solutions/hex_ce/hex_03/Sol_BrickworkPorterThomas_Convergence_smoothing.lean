-- Prove2me | solution 1 for BrickworkPorterThomas.Convergence.smoothing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:18:11.297084+00:00
-- url     : https://prove2.me/submissions/ecfd52c2-c998-49b7-846c-e0f45d71294e

import Mathlib
import Definitions.hex_a3.hex_d2.Def_BrickworkPorterThomas_Convergence_Densities
import Definitions.hex_0e.hex_d4.Def_BrickworkPorterThomas_Convergence_Circuit
import Theorems.hex_d6.hex_48.Thm_BrickworkPorterThomas_Convergence_output_basic

open MeasureTheory FourierTransform BrickworkPorterThomas.Convergence
open scoped ContDiff Convolution

namespace BPTSmooth

noncomputable def bump : ContDiffBump (0 : ℝ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩

noncomputable def φ : ℝ → ℂ := fun x => ((bump x : ℝ) : ℂ)
noncomputable def φs : ℝ → ℂ := fun x => (starRingEnd ℂ) (φ (-x))

lemma φ_cont : Continuous φ := Complex.continuous_ofReal.comp bump.continuous
lemma φ_smooth : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp bump.contDiff
lemma φs_cont : Continuous φs := by
  unfold φs; exact Complex.continuous_conj.comp (φ_cont.comp continuous_neg)

lemma φ_zero_out (x : ℝ) (hx : 1/2 ≤ |x|) : φ x = 0 := by
  have : bump x = 0 := by
    rw [← Function.notMem_support, bump.support_eq]
    simp [Metric.mem_ball, Real.dist_eq, bump]; linarith
  simp [φ, this]

lemma φs_zero_out (x : ℝ) (hx : 1/2 ≤ |x|) : φs x = 0 := by
  simp [φs, φ_zero_out (-x) (by rwa [abs_neg])]

lemma φ_cs : HasCompactSupport φ :=
  HasCompactSupport.intro (isCompact_closedBall 0 (1/2)) fun x hx => φ_zero_out x (by
    simp [Metric.mem_closedBall, Real.dist_eq] at hx; linarith)

lemma φs_cs : HasCompactSupport φs :=
  HasCompactSupport.intro (isCompact_closedBall 0 (1/2)) fun x hx => φs_zero_out x (by
    simp [Metric.mem_closedBall, Real.dist_eq] at hx; linarith)

lemma φ_int : Integrable φ := φ_cont.integrable_of_hasCompactSupport φ_cs
lemma φs_int : Integrable φs := φs_cont.integrable_of_hasCompactSupport φs_cs

lemma fourier_φs (ξ : ℝ) : 𝓕 φs ξ = (starRingEnd ℂ) (𝓕 φ ξ) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← integral_conj]
  rw [← integral_neg_eq_self]
  congr 1; funext v
  simp only [φs, neg_neg, smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal,
    Complex.conj_I]
  congr 2
  push_cast; ring

noncomputable def ψ : ℝ → ℂ := φ ⋆[ContinuousLinearMap.mul ℝ ℂ] φs

lemma ψ_eq : ψ = φ ⋆[ContinuousLinearMap.mul ℂ ℂ] φs := by
  funext x; simp [ψ, convolution_def]

lemma ψ_cs : HasCompactSupport ψ := φ_cs.convolution _ φs_cs
lemma ψ_smooth : ContDiff ℝ ∞ ψ :=
  φ_cs.contDiff_convolution_left _ φ_smooth φs_cont.locallyIntegrable
lemma ψ_cont : Continuous ψ := ψ_smooth.continuous
lemma ψ_int : Integrable ψ := ψ_cont.integrable_of_hasCompactSupport ψ_cs

lemma ψ_zero_out (x : ℝ) (hx : 1 ≤ |x|) : ψ x = 0 := by
  by_contra h
  have hs : x ∈ Function.support ψ := h
  have := support_convolution_subset (ContinuousLinearMap.mul ℝ ℂ) (μ := volume) hs
  obtain ⟨a, ha, b, hb, rfl⟩ := this
  have ha' : |a| < 1/2 := by
    by_contra h'; exact ha (φ_zero_out a (by linarith))
  have hb' : |b| < 1/2 := by
    by_contra h'; exact hb (φs_zero_out b (by linarith))
  have := abs_add_le a b
  linarith

lemma ψ_zero_val : ψ 0 = ((∫ t, (bump t) ^ 2 : ℝ) : ℂ) := by
  rw [ψ, convolution_def, ← integral_complex_ofReal]
  congr 1; funext t
  simp [φs, φ, sq]

lemma Z_pos : 0 < ∫ t, (bump t) ^ 2 := by
  have hc : Continuous (fun t => (bump t) ^ 2) := bump.continuous.pow 2
  have hcs : HasCompactSupport (fun t => (bump t) ^ 2) :=
    bump.hasCompactSupport.comp_left (g := fun y : ℝ => y ^ 2) (by norm_num)
  have hi : Integrable (fun t => (bump t) ^ 2) := hc.integrable_of_hasCompactSupport hcs
  have h1 : ∫ t in Set.Icc (-(1/4 : ℝ)) (1/4), (bump t) ^ 2 = 1/2 := by
    rw [setIntegral_congr_fun measurableSet_Icc (g := fun _ => (1 : ℝ))]
    · simp; norm_num
    · intro t ht
      have : bump t = 1 := bump.one_of_mem_closedBall (by
        simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, bump]
        rw [abs_le]; exact ⟨ht.1, ht.2⟩)
      simp [this]
  have h2 : ∫ t in Set.Icc (-(1/4 : ℝ)) (1/4), (bump t) ^ 2 ≤ ∫ t, (bump t) ^ 2 :=
    setIntegral_le_integral hi (Filter.Eventually.of_forall fun t => sq_nonneg _)
  linarith

noncomputable def Z : ℝ := ∫ t, (bump t) ^ 2

noncomputable def ψS : SchwartzMap ℝ ℂ := ψ_cs.toSchwartzMap ψ_smooth

lemma ψS_coe : (ψS : ℝ → ℂ) = ψ := rfl

lemma Fψ_coe : ((𝓕 ψS : SchwartzMap ℝ ℂ) : ℝ → ℂ) = 𝓕 ψ := by
  rw [SchwartzMap.fourier_coe, ψS_coe]

lemma Fψ_int : Integrable (𝓕 ψ) := by rw [← Fψ_coe]; exact (𝓕 ψS).integrable

lemma Fψ_real (x : ℝ) : 𝓕 ψ x = ((‖𝓕 φ x‖ ^ 2 : ℝ) : ℂ) := by
  rw [ψ_eq, Real.fourier_mul_convolution_eq φ_int φs_int, fourier_φs, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

lemma Fψ_re (x : ℝ) : ((𝓕 ψ x).re : ℂ) = 𝓕 ψ x := by
  rw [Fψ_real, Complex.ofReal_re]

lemma inv_formula (t : ℝ) :
    ∫ x, Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) * 𝓕 ψ x = ψ (t / (2 * Real.pi)) := by
  have h := congrFun (Continuous.fourierInv_fourier_eq ψ_cont ψ_int Fψ_int) (t / (2 * Real.pi))
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at h
  rw [← h]
  congr 1; funext v
  rw [smul_eq_mul]
  congr 3
  field_simp

noncomputable def K : ℝ → ℝ := fun x => (𝓕 ψ x).re / Z

lemma K_nonneg (x : ℝ) : 0 ≤ K x := by
  unfold K
  have : (𝓕 ψ x).re = ‖𝓕 φ x‖ ^ 2 := by rw [Fψ_real, Complex.ofReal_re]
  rw [this]; exact div_nonneg (sq_nonneg _) Z_pos.le

lemma K_smooth : ContDiff ℝ ∞ K := by
  have h1 : ContDiff ℝ ∞ (𝓕 ψ) := by rw [← Fψ_coe]; exact (𝓕 ψS).smooth ⊤
  exact (Complex.reCLM.contDiff.comp h1).div_const _

lemma K_int : Integrable K := (Fψ_int.re).div_const _

lemma K_integral : ∫ x, K x = 1 := by
  unfold K
  rw [integral_div, show (∫ a, (𝓕 ψ a).re) = (∫ a, 𝓕 ψ a).re from integral_re Fψ_int]
  have h := inv_formula 0
  simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul, zero_div] at h
  rw [h, ψ_zero_val, Complex.ofReal_re]
  exact div_self Z_pos.ne'

lemma K_moment : Integrable (fun x => |x| * K x) := by
  have h := (𝓕 ψS).integrable_pow_mul (μ := volume) 1
  rw [Fψ_coe] at h
  refine (h.div_const Z).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact (continuous_abs.mul K_smooth.continuous).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_abs, pow_one, Real.norm_eq_abs, mul_div_assoc]
    gcongr
    unfold K
    rw [abs_div, abs_of_pos (show (0:ℝ) < Z from Z_pos)]
    exact div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) (show (0:ℝ) < Z from Z_pos).le

lemma K_char (t : ℝ) (ht : 2 * Real.pi ≤ |t|) : charDensity K t = 0 := by
  unfold charDensity
  have : (fun x => Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) * (K x : ℂ)) =
      fun x => (Z : ℂ)⁻¹ * (Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) * 𝓕 ψ x) := by
    funext x; unfold K
    rw [Complex.ofReal_div, Fψ_re]; ring
  rw [this, integral_const_mul, inv_formula, ψ_zero_out, mul_zero]
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
  rw [le_div_iff₀ (by positivity)]; linarith


noncomputable def Ks (σ : ℝ) : ℝ → ℝ := fun x => K (x / σ) / σ

lemma Ks_nonneg {σ : ℝ} (hσ : 0 < σ) (x : ℝ) : 0 ≤ Ks σ x := div_nonneg (K_nonneg _) hσ.le

lemma Ks_smooth (σ : ℝ) : ContDiff ℝ ∞ (Ks σ) :=
  (K_smooth.comp (contDiff_id.div_const σ)).div_const σ

lemma Ks_cont (σ : ℝ) : Continuous (Ks σ) := (Ks_smooth σ).continuous

lemma Ks_int {σ : ℝ} (hσ : 0 < σ) : Integrable (Ks σ) :=
  (K_int.comp_div hσ.ne').div_const σ

lemma Ks_integral {σ : ℝ} (hσ : 0 < σ) : ∫ x, Ks σ x = 1 := by
  unfold Ks
  rw [integral_div, Measure.integral_comp_div (fun x => K x) σ, K_integral, abs_of_pos hσ,
    smul_eq_mul, mul_one, div_self hσ.ne']

lemma Ks_moment_eq {σ : ℝ} (hσ : 0 < σ) :
    (fun x => |x| * Ks σ x) = fun x => (fun u => |u| * K u) (x / σ) := by
  funext x; simp only [Ks]; rw [abs_div, abs_of_pos hσ]; ring

lemma Ks_moment_int {σ : ℝ} (hσ : 0 < σ) : Integrable (fun x => |x| * Ks σ x) := by
  rw [Ks_moment_eq hσ]; exact K_moment.comp_div hσ.ne'

lemma Ks_moment {σ : ℝ} (hσ : 0 < σ) : ∫ x, |x| * Ks σ x = σ * ∫ x, |x| * K x := by
  rw [Ks_moment_eq hσ, Measure.integral_comp_div (fun u => |u| * K u) σ, abs_of_pos hσ,
    smul_eq_mul]

lemma Ks_char {σ : ℝ} (hσ : 0 < σ) (s : ℝ) : charDensity (Ks σ) s = charDensity K (σ * s) := by
  unfold charDensity Ks
  have h : (fun x : ℝ => Complex.exp (((s * x : ℝ) : ℂ) * Complex.I) * ((K (x / σ) / σ : ℝ) : ℂ)) =
      fun x => (fun u : ℝ => (σ : ℂ)⁻¹ *
        (Complex.exp ((((σ * s) * u : ℝ) : ℂ) * Complex.I) * (K u : ℂ))) (x / σ) := by
    funext x
    beta_reduce
    rw [show σ * s * (x / σ) = s * x by field_simp]
    push_cast; ring
  rw [h, Measure.integral_comp_div (fun u : ℝ => (σ : ℂ)⁻¹ *
        (Complex.exp ((((σ * s) * u : ℝ) : ℂ) * Complex.I) * (K u : ℂ))) σ,
    integral_const_mul, abs_of_pos hσ, Complex.real_smul,
    mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hσ.ne')]

lemma charF (F : ℝ → ℝ) (s : ℝ) :
    charDensity F s = 𝓕 (fun x => (F x : ℂ)) (-(2 * Real.pi)⁻¹ * s) := by
  unfold charDensity
  rw [Real.fourier_real_eq_integral_exp_smul]
  congr 1; funext v
  rw [smul_eq_mul]
  have : -2 * Real.pi * v * (-(2 * Real.pi)⁻¹ * s) = s * v := by
    field_simp
  rw [this]

lemma conv_char (g k : ℝ → ℝ) (hg : Integrable g) (hk : Integrable k) (s : ℝ) :
    charDensity (g ⋆[ContinuousLinearMap.mul ℝ ℝ] k) s = charDensity g s * charDensity k s := by
  rw [charF, charF g, charF k]
  have : (fun x => ((g ⋆[ContinuousLinearMap.mul ℝ ℝ] k) x : ℂ)) =
      (fun x => (g x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun x => (k x : ℂ)) := by
    funext x
    simp only [convolution_def, ContinuousLinearMap.mul_apply']
    rw [← integral_complex_ofReal]; push_cast; rfl
  rw [this]; exact Real.fourier_mul_convolution_eq hg.ofReal hk.ofReal _

lemma conv_smooth (g k : ℝ → ℝ) (hg : Integrable g) (hgs : ∀ x, x ∉ Set.Icc (0:ℝ) 1 → g x = 0)
    (hk : ContDiff ℝ ∞ k) : ContDiff ℝ ∞ (g ⋆[ContinuousLinearMap.mul ℝ ℝ] k) := by
  rw [contDiff_iff_contDiffAt]
  intro x0
  let χ : ContDiffBump (0:ℝ) := ⟨|x0| + 2, |x0| + 3, by positivity, by linarith⟩
  let k' : ℝ → ℝ := fun x => χ x * k x
  have hk'c : HasCompactSupport k' := χ.hasCompactSupport.mul_right
  have hk's : ContDiff ℝ ∞ k' := χ.contDiff.mul hk
  have h1 : ContDiff ℝ ∞ (g ⋆[ContinuousLinearMap.mul ℝ ℝ] k') :=
    hk'c.contDiff_convolution_right _ hg.locallyIntegrable hk's
  refine h1.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds x0 one_pos] with x hx
  simp only [convolution_def, ContinuousLinearMap.mul_apply']
  congr 1; funext t
  by_cases ht : t ∈ Set.Icc (0:ℝ) 1
  · have : χ (x - t) = 1 := by
      apply χ.one_of_mem_closedBall
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
      have := le_abs_self x0
      have := neg_abs_le x0
      rcases ht with ⟨h0, h1⟩
      change -(|x0| + 2) ≤ x - t ∧ x - t ≤ |x0| + 2
      constructor <;> linarith
    simp [k', this]
  · simp [hgs t ht]

noncomputable def ft (f : ℝ → ℝ) : ℝ → ℝ := Set.indicator (Set.Icc (0:ℝ) 1) f

lemma ft_mem {f : ℝ → ℝ} {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : ft f x = f x := by
  simp [ft, hx]

lemma ft_not {f : ℝ → ℝ} {x : ℝ} (hx : x ∉ Set.Icc (0:ℝ) 1) : ft f x = 0 := by
  simp [ft, hx]

lemma ft_nonneg {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (x : ℝ) : 0 ≤ ft f x := by
  by_cases hx : x ∈ Set.Icc (0:ℝ) 1
  · rw [ft_mem hx]; exact hf0 x
  · rw [ft_not hx]

lemma ft_le {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hanti : AntitoneOn f (Set.Icc 0 1)) (x : ℝ) :
    ft f x ≤ f 0 := by
  by_cases hx : x ∈ Set.Icc (0:ℝ) 1
  · rw [ft_mem hx]; exact hanti ⟨le_refl _, zero_le_one⟩ hx hx.1
  · rw [ft_not hx]; exact hf0 0

lemma shift_pos (f : ℝ → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hanti : AntitoneOn f (Set.Icc 0 1))
    (hfi : Integrable (ft f)) (t : ℝ) (ht : 0 ≤ t) :
    ∫ x, |ft f x - ft f (x - t)| ≤ 2 * t * f 0 := by
  have hind0 : ∀ x, 0 ≤ (Set.Ico 0 t).indicator (ft f) x :=
    fun x => Set.indicator_nonneg (fun y _ => ft_nonneg hf0 y) x
  have hpt : ∀ x, |ft f x - ft f (x - t)| ≤
      ft f (x - t) - ft f x + 2 * (Set.Ico 0 t).indicator (ft f) x := by
    intro x
    have hi := hind0 x
    by_cases hx : x ∈ Set.Icc (0:ℝ) 1
    · by_cases hxt : x - t ∈ Set.Icc (0:ℝ) 1
      · have hle : f x ≤ f (x - t) := hanti hxt hx (by linarith)
        rw [ft_mem hx, ft_mem hxt, abs_of_nonpos (by linarith)]; linarith
      · have hxlt : x < t := by
          by_contra h; push Not at h; exact hxt ⟨by linarith, by linarith [hx.2]⟩
        rw [ft_not hxt, Set.indicator_of_mem (show x ∈ Set.Ico 0 t from ⟨hx.1, hxlt⟩), ft_mem hx,
          sub_zero, abs_of_nonneg (hf0 x)]
        linarith
    · rw [ft_not hx, zero_sub, abs_neg, abs_of_nonneg (ft_nonneg hf0 _)]; linarith
  have hi1 : Integrable (fun x => ft f (x - t)) := hfi.comp_sub_right t
  have hi2 : Integrable ((Set.Ico 0 t).indicator (ft f)) := hfi.indicator measurableSet_Ico
  have hiL : Integrable (fun x => |ft f x - ft f (x - t)|) := (hfi.sub hi1).abs
  have hiR : Integrable (fun x => ft f (x - t) - ft f x + 2 * (Set.Ico 0 t).indicator (ft f) x) :=
    (hi1.sub hfi).add (hi2.const_mul 2)
  calc ∫ x, |ft f x - ft f (x - t)|
      ≤ ∫ x, (ft f (x - t) - ft f x + 2 * (Set.Ico 0 t).indicator (ft f) x) :=
        integral_mono hiL hiR hpt
    _ = 2 * ∫ x in Set.Ico 0 t, ft f x := by
        have e1 : ∫ x, (ft f (x - t) - ft f x + 2 * (Set.Ico 0 t).indicator (ft f) x) =
            (∫ x, (ft f (x - t) - ft f x)) + ∫ x, 2 * (Set.Ico 0 t).indicator (ft f) x :=
          integral_add (hi1.sub hfi) (hi2.const_mul 2)
        have e2 : ∫ x, (ft f (x - t) - ft f x) = (∫ x, ft f (x - t)) - ∫ x, ft f x :=
          integral_sub hi1 hfi
        rw [e1, e2,
          integral_sub_right_eq_self (fun x => ft f x) t, integral_const_mul,
          integral_indicator measurableSet_Ico]
        ring
    _ ≤ 2 * (t * f 0) := by
        gcongr
        have hb := norm_setIntegral_le_of_norm_le_const (s := Set.Ico (0:ℝ) t) (f := ft f)
          (C := f 0) (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)
          (fun x _ => by rw [Real.norm_eq_abs, abs_of_nonneg (ft_nonneg hf0 x)]; exact ft_le hf0 hanti x)
        rw [Real.volume_real_Ico_of_le ht, sub_zero] at hb
        calc ∫ x in Set.Ico 0 t, ft f x ≤ ‖∫ x in Set.Ico 0 t, ft f x‖ := Real.le_norm_self _
          _ ≤ f 0 * t := hb
          _ = t * f 0 := mul_comm _ _
    _ = 2 * t * f 0 := by ring

lemma shift_all (f : ℝ → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hanti : AntitoneOn f (Set.Icc 0 1))
    (hfi : Integrable (ft f)) (t : ℝ) :
    ∫ x, |ft f x - ft f (x - t)| ≤ 2 * f 0 * |t| := by
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]; linarith [shift_pos f hf0 hanti hfi t ht]
  · have e : ∫ x, |ft f x - ft f (x - t)| = ∫ x, |ft f x - ft f (x - (-t))| := by
      have := integral_sub_right_eq_self (μ := volume) (fun y => |ft f (y + t) - ft f y|) t
      simp only [sub_add_cancel] at this
      rw [this]
      congr 1; funext x; rw [abs_sub_comm, sub_neg_eq_add]
    rw [e, abs_of_neg ht]
    linarith [shift_pos f hf0 hanti hfi (-t) (by linarith)]

lemma conv_L1 (g k : ℝ → ℝ) (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hgi : Integrable g)
    (B : ℝ) (hgB : ∀ x, g x ≤ B)
    (hk0 : ∀ x, 0 ≤ k x) (hkc : Continuous k) (hki : Integrable k) (hk1 : ∫ x, k x = 1)
    (hkm : Integrable (fun t => |t| * k t)) (C : ℝ)
    (hshift : ∀ t, ∫ x, |g x - g (x - t)| ≤ C * |t|) :
    ∫ x, |g x - (g ⋆[ContinuousLinearMap.mul ℝ ℝ] k) x| ≤ C * ∫ t, |t| * k t := by
  have hconv : ∀ x, (g ⋆[ContinuousLinearMap.mul ℝ ℝ] k) x = ∫ t, g (x - t) * k t := by
    intro x; rw [convolution_eq_swap]; simp [ContinuousLinearMap.mul_apply']
  have hint_x : ∀ x, Integrable (fun t => g (x - t) * k t) := fun x =>
    hki.bdd_mul (c := B) ((hgm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg0 _)]; exact hgB _)
  have hpt : ∀ x, |g x - (g ⋆[ContinuousLinearMap.mul ℝ ℝ] k) x| ≤
      ∫ t, |g x - g (x - t)| * k t := by
    intro x
    have e1 : g x = ∫ t, g x * k t := by rw [integral_const_mul, hk1, mul_one]
    rw [hconv, show g x - ∫ t, g (x - t) * k t = ∫ t, (g x - g (x - t)) * k t by
      conv_lhs => rw [e1]
      rw [← integral_sub (hki.const_mul _) (hint_x x)]
      congr 1; funext t; ring]
    refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
    congr 1; funext t; rw [abs_mul, abs_of_nonneg (hk0 t)]
  have hH : Integrable (Function.uncurry fun x t => |g x - g (x - t)| * k t)
      (volume.prod volume) := by
    have hb1 : Integrable (fun p : ℝ × ℝ => g p.1 * k p.2) (volume.prod volume) :=
      hgi.mul_prod hki
    have hb2 : Integrable (fun p : ℝ × ℝ => k p.2 * g (p.1 - p.2)) (volume.prod volume) := by
      have := hki.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hgi (μ := volume)
      simpa [ContinuousLinearMap.mul_apply'] using this
    refine (hb1.add hb2).mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · have hm : Measurable (Function.uncurry fun x t => |g x - g (x - t)| * k t) := by
        change Measurable (fun p : ℝ × ℝ => |g p.1 - g (p.1 - p.2)| * k p.2)
        exact ((hgm.comp measurable_fst).sub (hgm.comp (measurable_fst.sub measurable_snd))).abs.mul
          (hkc.measurable.comp measurable_snd)
      exact hm.aestronglyMeasurable
    · change ‖|g p.1 - g (p.1 - p.2)| * k p.2‖ ≤ g p.1 * k p.2 + k p.2 * g (p.1 - p.2)
      rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hk0 _)]
      have h1 : |g p.1 - g (p.1 - p.2)| ≤ g p.1 + g (p.1 - p.2) := by
        have := abs_sub (g p.1) (g (p.1 - p.2))
        rwa [abs_of_nonneg (hg0 _), abs_of_nonneg (hg0 _)] at this
      nlinarith [hk0 p.2]
  have hLi : Integrable (fun x => |g x - (g ⋆[ContinuousLinearMap.mul ℝ ℝ] k) x|) :=
    (hgi.sub (hgi.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hki)).abs
  calc ∫ x, |g x - (g ⋆[ContinuousLinearMap.mul ℝ ℝ] k) x|
      ≤ ∫ x, ∫ t, |g x - g (x - t)| * k t :=
        integral_mono hLi hH.integral_prod_left hpt
    _ = ∫ t, ∫ x, |g x - g (x - t)| * k t := integral_integral_swap hH
    _ = ∫ t, (∫ x, |g x - g (x - t)|) * k t := by
        congr 1; funext t; rw [integral_mul_const]
    _ ≤ ∫ t, C * (|t| * k t) := by
        refine integral_mono ?_ (hkm.const_mul C) (fun t => ?_)
        · have := hH.integral_prod_right
          refine this.congr (Filter.Eventually.of_forall fun t => ?_)
          change ∫ x, |g x - g (x - t)| * k t = (∫ x, |g x - g (x - t)|) * k t
          rw [integral_mul_const]
        · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hshift t) (hk0 t)
    _ = C * ∫ t, |t| * k t := integral_const_mul _ _

lemma density_set (f : ℝ → ℝ) (hf : IsDensity f) (s : Set ℝ) (hs : MeasurableSet s) :
    (densityLaw f s).toReal = ∫ x in s, f x := by
  unfold densityLaw
  rw [withDensity_apply _ hs, ← ofReal_integral_eq_lintegral_ofReal hf.2.2.1.integrableOn
    (Filter.Eventually.of_forall hf.2.1), ENNReal.toReal_ofReal
    (setIntegral_nonneg hs fun x _ => hf.2.1 x)]

lemma tv_le_L1 (f g : ℝ → ℝ) (hf : IsDensity f) (hg : IsDensity g) :
    dTV f g ≤ (1 / 2) * ∫ x, |f x - g x| := by
  have hfi := hf.2.2.1
  have hgi := hg.2.2.1
  have hD : Integrable (fun x => f x - g x) := hfi.sub hgi
  unfold dTV FoundationsRL.DECLower.tvDist
  apply ciSup_le
  rintro ⟨s, hs⟩
  simp only
  rw [density_set f hf s hs, density_set g hg s hs, ← integral_sub hfi.integrableOn hgi.integrableOn]
  set a := ∫ x in s, (f x - g x)
  set b := ∫ x in sᶜ, (f x - g x)
  have hab : a + b = 0 := by
    rw [integral_add_compl hs hD, integral_sub hfi hgi, hf.2.2.2, hg.2.2.2, sub_self]
  have ha : |a| ≤ ∫ x in s, |f x - g x| := abs_integral_le_integral_abs
  have hb : |b| ≤ ∫ x in sᶜ, |f x - g x| := abs_integral_le_integral_abs
  have htot : (∫ x in s, |f x - g x|) + ∫ x in sᶜ, |f x - g x| = ∫ x, |f x - g x| :=
    integral_add_compl hs hD.abs
  have : b = -a := by linarith
  rw [this, abs_neg] at hb
  linarith


theorem smoothing_main : ∀ a : ℝ, 0 < a → ∃ a' : ℝ, a < a' ∧
    ∀ (M l : ℕ) (b : Bits (2 * M)) (f : ℝ → ℝ), 1 ≤ M →
      Measurable f → (∀ x, 0 ≤ f x) → outputLaw M l b = densityLaw f →
      AntitoneOn f (Set.Icc 0 1) → AbsolutelyContinuousOnInterval f 0 1 →
      ∫ x in (0 : ℝ)..1, |deriv f x| = a * (2 : ℝ) ^ (2 * M) →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ fs : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fs ∧ IsDensity fs ∧
          dTV f fs ≤ ε ∧
          ∀ s : ℝ, a' * (2 : ℝ) ^ (2 * M) / ε < |s| → charDensity fs s = 0 := by
  intro a ha
  obtain ⟨m1, hm1def⟩ : ∃ m1, m1 = ∫ x, |x| * K x := ⟨_, rfl⟩
  have hm1 : 0 ≤ m1 := by
    rw [hm1def]; exact integral_nonneg fun x => mul_nonneg (abs_nonneg x) (K_nonneg x)
  obtain ⟨m, hmdef⟩ : ∃ m, m = m1 + 1 := ⟨_, rfl⟩
  have hmpos : 0 < m := by linarith
  refine ⟨max (a + 1) (2 * Real.pi * (1 + a) * m),
    lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
  intro M l b f hM hfm hf0 hlaw hanti hac hderiv ε hε hε1
  have hD1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * M) := one_le_pow₀ (by norm_num)
  generalize hD : (2 : ℝ) ^ (2 * M) = D at hderiv hD1 ⊢
  have hD0 : 0 ≤ D := by linarith
  obtain ⟨hprob, hsupp, -⟩ := output_basic M l b
  rw [hlaw] at hprob hsupp
  have hlin : ∫⁻ x, ENNReal.ofReal (f x) = 1 := by
    have := hprob.measure_univ
    rwa [densityLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  have hfi : Integrable f := by
    refine ⟨hfm.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have : (fun x => ‖f x‖ₑ) = fun x => ENNReal.ofReal (f x) := by
      funext x; rw [Real.enorm_eq_ofReal (hf0 x)]
    rw [this, hlin]; exact ENNReal.one_lt_top
  have hf1 : ∫ x, f x = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf0)
      hfm.aestronglyMeasurable, hlin, ENNReal.toReal_one]
  have hzero : ∀ᵐ x, x ∉ Set.Icc (0:ℝ) 1 → f x = 0 := by
    have h1 : ∫⁻ x in (Set.Icc (0:ℝ) 1)ᶜ, ENNReal.ofReal (f x) = 0 := by
      rwa [densityLaw, withDensity_apply _ measurableSet_Icc.compl] at hsupp
    rw [lintegral_eq_zero_iff hfm.ennreal_ofReal, Filter.EventuallyEq,
      ae_restrict_iff' measurableSet_Icc.compl] at h1
    filter_upwards [h1] with x hx hxn
    have := hx hxn
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at this
    exact le_antisymm this (hf0 x)
  have hae : f =ᵐ[volume] ft f := by
    filter_upwards [hzero] with x hx
    by_cases h : x ∈ Set.Icc (0:ℝ) 1
    · rw [ft_mem h]
    · rw [ft_not h, hx h]
  have hftm : Measurable (ft f) := hfm.indicator measurableSet_Icc
  have hfti : Integrable (ft f) := hfi.congr hae
  have hft1 : ∫ x, ft f x = 1 := by rw [← integral_congr_ae hae, hf1]
  have hftD : IsDensity (ft f) := ⟨hftm, ft_nonneg hf0, hfti, hft1⟩
  have hlaw_eq : densityLaw f = densityLaw (ft f) := by
    unfold densityLaw
    apply withDensity_congr_ae
    filter_upwards [hae] with x hx; rw [hx]
  have hIcc1 : ∫ x in Set.Icc (0:ℝ) 1, f x = 1 := by
    rw [show ∫ x in Set.Icc (0:ℝ) 1, f x = ∫ x, ft f x from
      (integral_indicator measurableSet_Icc).symm, hft1]
  have hf1le : f 1 ≤ 1 := by
    have h := setIntegral_mono_on
      ((continuous_const : Continuous fun _ : ℝ => f 1).integrableOn_Icc (a := 0) (b := 1))
      hfi.integrableOn measurableSet_Icc
      (fun x hx => hanti hx ⟨zero_le_one, le_refl _⟩ hx.2)
    rw [setIntegral_const, Real.volume_real_Icc_of_le zero_le_one, hIcc1] at h
    simpa using h
  have hf0le : f 0 ≤ 1 + a * D := by
    have hftc := hac.integral_deriv_eq_sub
    have habs : -(∫ x in (0:ℝ)..1, deriv f x) ≤ ∫ x in (0:ℝ)..1, |deriv f x| := by
      have := intervalIntegral.abs_integral_le_integral_abs (f := deriv f) (μ := volume)
        (zero_le_one : (0:ℝ) ≤ 1)
      linarith [neg_le_abs (∫ x in (0:ℝ)..1, deriv f x)]
    rw [hftc, hderiv] at habs
    linarith
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = ε / ((1 + a) * D * m) := ⟨_, rfl⟩
  have hden : 0 < (1 + a) * D * m := by
    have : 0 < D := by linarith
    positivity
  have hσ : 0 < σ := by rw [hσdef]; exact div_pos hε hden
  obtain ⟨fs, hfsdef⟩ : ∃ fs, fs = ft f ⋆[ContinuousLinearMap.mul ℝ ℝ] Ks σ := ⟨_, rfl⟩
  have hfs_smooth : ContDiff ℝ ∞ fs := by
    rw [hfsdef]; exact conv_smooth _ _ hfti (fun x hx => ft_not hx) (Ks_smooth σ)
  have hfsi : Integrable fs := by
    rw [hfsdef]; exact hfti.integrable_convolution _ (Ks_int hσ)
  have hfs0 : ∀ x, 0 ≤ fs x := fun x => by
    rw [hfsdef]
    simp only [convolution_def, ContinuousLinearMap.mul_apply']
    exact integral_nonneg fun t => mul_nonneg (ft_nonneg hf0 t) (Ks_nonneg hσ _)
  have hfs1 : ∫ x, fs x = 1 := by
    rw [hfsdef, integral_convolution _ hfti (Ks_int hσ), hft1, Ks_integral hσ]; simp
  have hfsD : IsDensity fs := ⟨hfs_smooth.continuous.measurable, hfs0, hfsi, hfs1⟩
  refine ⟨fs, hfs_smooth, hfsD, ?_, ?_⟩
  · have h1 : dTV f fs = dTV (ft f) fs := by unfold dTV; rw [hlaw_eq]
    rw [h1]
    refine (tv_le_L1 _ _ hftD hfsD).trans ?_
    have hL := conv_L1 (ft f) (Ks σ) hftm (ft_nonneg hf0) hfti (f 0) (ft_le hf0 hanti)
      (Ks_nonneg hσ) (Ks_cont σ) (Ks_int hσ) (Ks_integral hσ) (Ks_moment_int hσ) (2 * f 0)
      (shift_all f hf0 hanti hfti)
    rw [Ks_moment hσ, ← hm1def, ← hfsdef] at hL
    have hf0nn : 0 ≤ f 0 := hf0 0
    have e : (1 + a) * D * (σ * m) = ε := by
      rw [hσdef]; field_simp
    have h3 : 1 + a * D ≤ (1 + a) * D := by nlinarith
    have key : f 0 * (σ * m1) ≤ ε := by
      calc f 0 * (σ * m1) ≤ ((1 + a) * D) * (σ * m) :=
            mul_le_mul (hf0le.trans h3) (mul_le_mul_of_nonneg_left (by linarith) hσ.le)
              (mul_nonneg hσ.le hm1) (by positivity)
        _ = ε := by rw [← e]
    linarith
  · intro s hs
    have hA : 2 * Real.pi * (1 + a) * m ≤ max (a + 1) (2 * Real.pi * (1 + a) * m) :=
      le_max_right _ _
    have hle : 2 * Real.pi / σ ≤ |s| := by
      have e : 2 * Real.pi / σ = 2 * Real.pi * (1 + a) * m * D / ε := by
        rw [hσdef]; field_simp
      rw [e]
      refine le_trans ?_ hs.le
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hA hD0) hε.le
    rw [hfsdef, conv_char _ _ hfti (Ks_int hσ), Ks_char hσ, K_char (σ * s) ?_, mul_zero]
    rw [abs_mul, abs_of_pos hσ]
    rw [div_le_iff₀ hσ] at hle
    linarith

end BPTSmooth

theorem solution : ∀ a : ℝ, 0 < a → ∃ a' : ℝ, a < a' ∧
    ∀ (M l : ℕ) (b : Bits (2 * M)) (f : ℝ → ℝ), 1 ≤ M →
      Measurable f → (∀ x, 0 ≤ f x) → outputLaw M l b = densityLaw f →
      AntitoneOn f (Set.Icc 0 1) → AbsolutelyContinuousOnInterval f 0 1 →
      ∫ x in (0 : ℝ)..1, |deriv f x| = a * (2 : ℝ) ^ (2 * M) →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ fs : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fs ∧ IsDensity fs ∧
          dTV f fs ≤ ε ∧
          ∀ s : ℝ, a' * (2 : ℝ) ^ (2 * M) / ε < |s| → charDensity fs s = 0 :=
  BPTSmooth.smoothing_main
