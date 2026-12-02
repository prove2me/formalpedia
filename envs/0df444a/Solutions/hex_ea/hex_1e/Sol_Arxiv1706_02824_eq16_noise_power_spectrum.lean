-- Prove2me | solution 1 for Arxiv1706_02824.eq16_noise_power_spectrum
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-02T16:39:54.283247+00:00
-- url     : https://prove2.me/submissions/5cbc6efd-fabf-425f-ae9c-f7ff7cc7db18

import Mathlib
import Definitions.hex_d6.hex_df.Def_Arxiv1706_02824_Basic

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped ComplexConjugate FourierTransform Convolution RealInnerProductSpace

open Arxiv1706_02824

private lemma ft_eq_fourier (f : ℝ → ℂ) (u : ℝ) : ft f u = 𝓕 f u := by
  unfold ft
  rw [Real.fourier_real_eq_integral_exp_smul]
  congr 1; ext x
  rw [smul_eq_mul]
  congr 2
  push_cast; ring

private lemma cauchy_schwarz_real {f g : ℝ → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    (∫ x, |f x| * |g x|) ^ 2 ≤ (∫ x, f x ^ 2) * (∫ x, g x ^ 2) := by
  have hf2 : Integrable (fun x => f x ^ 2) volume := hf.integrable_sq
  have hg2 : Integrable (fun x => g x ^ 2) volume := hg.integrable_sq
  have hfg : Integrable (fun x => |f x| * |g x|) volume := hf.norm.integrable_mul hg.norm
  have hI1 : 0 ≤ ∫ x, f x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hI2 : 0 ≤ ∫ x, g x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ x, f x ^ 2) - 2 * t * (∫ x, |f x| * |g x|) + (∫ x, g x ^ 2) := by
    intro t
    have h0 : 0 ≤ ∫ x, (t * |f x| - |g x|) ^ 2 := integral_nonneg fun x => sq_nonneg _
    have hrew : (fun x => (t * |f x| - |g x|) ^ 2) =
        fun x => (t ^ 2 * f x ^ 2 - 2 * t * (|f x| * |g x|)) + g x ^ 2 := by
      ext x; nlinarith [sq_abs (f x), sq_abs (g x)]
    have hi1 : Integrable (fun x => t ^ 2 * f x ^ 2 - 2 * t * (|f x| * |g x|)) volume :=
      (hf2.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))
    rw [hrew, integral_add hi1 hg2, integral_sub (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at h0
    exact h0
  rcases eq_or_lt_of_le hI1 with h0 | hpos
  · have hzero : ∫ x, |f x| * |g x| = 0 := by
      by_contra hne
      have hspec := hquad ((∫ x, g x ^ 2) / (2 * (∫ x, |f x| * |g x|)) + 1)
      rw [← h0, mul_zero, zero_sub] at hspec
      have hnn : 0 < ∫ x, |f x| * |g x| :=
        lt_of_le_of_ne (integral_nonneg fun x => mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Ne.symm hne)
      have heq : -(2 * ((∫ x, g x ^ 2) / (2 * (∫ x, |f x| * |g x|)) + 1) * (∫ x, |f x| * |g x|)) +
          (∫ x, g x ^ 2) = -2 * (∫ x, |f x| * |g x|) := by
        field_simp [hnn.ne']; ring
      linarith
    rw [hzero, ← h0]; simp
  · have hspec := hquad ((∫ x, |f x| * |g x|) / (∫ x, f x ^ 2))
    have hmul := mul_nonneg hpos.le hspec
    have heq : (∫ x, f x ^ 2) *
        (((∫ x, |f x| * |g x|) / (∫ x, f x ^ 2)) ^ 2 * (∫ x, f x ^ 2) -
          2 * ((∫ x, |f x| * |g x|) / (∫ x, f x ^ 2)) * (∫ x, |f x| * |g x|) + (∫ x, g x ^ 2)) =
        (∫ x, f x ^ 2) * (∫ x, g x ^ 2) - (∫ x, |f x| * |g x|) ^ 2 := by
      field_simp [hpos.ne']; ring
    linarith

private lemma autocorr_continuous {f : ℝ → ℝ} (hf2 : MemLp f 2 volume) :
    Continuous (autocorr f) := by
  have hmem_add : ∀ (g : ℝ → ℝ) (h : ℝ), MemLp g 2 volume → MemLp (fun y => g (h + y)) 2 volume :=
    fun g h hg => hg.comp_measurePreserving (measurePreserving_add_left volume h)
  have hdiff_bound : ∀ (g φ : ℝ → ℝ) (hg : MemLp g 2 volume) (hφ : MemLp φ 2 volume) (h : ℝ),
      |autocorr g h - autocorr φ h| ≤
        (Real.sqrt (∫ y, g y ^ 2) + Real.sqrt (∫ y, φ y ^ 2)) *
          Real.sqrt (∫ y, (g y - φ y) ^ 2) := by
    intro g φ hg hφ h
    unfold autocorr
    have hi1 : Integrable (fun y => g y * g (h + y)) volume := hg.integrable_mul (hmem_add g h hg)
    have hi2 : Integrable (fun y => φ y * φ (h + y)) volume := hφ.integrable_mul (hmem_add φ h hφ)
    rw [← integral_sub hi1 hi2]
    have hsplit : ∀ y : ℝ, |g y * g (h + y) - φ y * φ (h + y)| ≤
        |g y - φ y| * |g (h + y)| + |φ y| * |g (h + y) - φ (h + y)| := by
      intro y
      have heq : g y * g (h + y) - φ y * φ (h + y) =
          (g y - φ y) * g (h + y) + φ y * (g (h + y) - φ (h + y)) := by ring
      rw [heq]
      calc |(g y - φ y) * g (h + y) + φ y * (g (h + y) - φ (h + y))|
          ≤ |(g y - φ y) * g (h + y)| + |φ y * (g (h + y) - φ (h + y))| := abs_add_le _ _
        _ = |g y - φ y| * |g (h + y)| + |φ y| * |g (h + y) - φ (h + y)| := by
            rw [abs_mul, abs_mul]
    have ht1 : Integrable (fun y => |g y - φ y| * |g (h + y)|) volume :=
      (hg.sub hφ).norm.integrable_mul (hmem_add g h hg).norm
    have ht2 : Integrable (fun y => |φ y| * |g (h + y) - φ (h + y)|) volume :=
      hφ.norm.integrable_mul (hmem_add (fun y => g y - φ y) h (hg.sub hφ)).norm
    have hstep1 : |∫ y, (g y * g (h + y) - φ y * φ (h + y))| ≤
        (∫ y, |g y - φ y| * |g (h + y)|) + (∫ y, |φ y| * |g (h + y) - φ (h + y)|) := by
      calc |∫ y, (g y * g (h + y) - φ y * φ (h + y))|
          ≤ ∫ y, |g y * g (h + y) - φ y * φ (h + y)| := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun y => g y * g (h + y) - φ y * φ (h + y))
        _ ≤ ∫ y, (|g y - φ y| * |g (h + y)| + |φ y| * |g (h + y) - φ (h + y)|) :=
            integral_mono (hi1.sub hi2).norm (ht1.add ht2) hsplit
        _ = _ := integral_add ht1 ht2
    have hcs1 : ∫ y, |g y - φ y| * |g (h + y)| ≤
        Real.sqrt (∫ y, (g y - φ y) ^ 2) * Real.sqrt (∫ y, g y ^ 2) := by
      have hcs := cauchy_schwarz_real (hg.sub hφ) (hmem_add g h hg)
      rw [integral_add_left_eq_self (fun y => g y ^ 2) h] at hcs
      have hsqrt := Real.sqrt_le_sqrt hcs
      rw [Real.sqrt_sq (integral_nonneg fun y => mul_nonneg (abs_nonneg _) (abs_nonneg _)),
        Real.sqrt_mul (integral_nonneg fun y => sq_nonneg _)] at hsqrt
      exact hsqrt
    have hcs2 : ∫ y, |φ y| * |g (h + y) - φ (h + y)| ≤
        Real.sqrt (∫ y, φ y ^ 2) * Real.sqrt (∫ y, (g y - φ y) ^ 2) := by
      have hcs := cauchy_schwarz_real hφ (hmem_add (fun y => g y - φ y) h (hg.sub hφ))
      rw [integral_add_left_eq_self (fun y => (g y - φ y) ^ 2) h] at hcs
      have hsqrt := Real.sqrt_le_sqrt hcs
      rw [Real.sqrt_sq (integral_nonneg fun y => mul_nonneg (abs_nonneg _) (abs_nonneg _)),
        Real.sqrt_mul (integral_nonneg fun y => sq_nonneg _)] at hsqrt
      exact hsqrt
    linarith
  rw [Metric.continuous_iff]
  intro h0 ε hε
  let B : ℝ := Real.sqrt (∫ y, f y ^ 2) + 1
  have hBpos : 0 < B := by positivity
  let η : ℝ := min 1 (ε / (6 * B))
  have hηpos : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
  have hf2' : MemLp f (ENNReal.ofReal 2) volume := by simpa using hf2
  obtain ⟨φ, hφ_supp, hφ_err, hφ_cont, hφ_mem'⟩ :=
    hf2'.exists_hasCompactSupport_integral_rpow_sub_le (by norm_num : (0 : ℝ) < 2) (sq_pos_of_pos hηpos)
  have hφ_mem : MemLp φ 2 volume := by simpa using hφ_mem'
  have hφ_err2 : ∫ y, (f y - φ y) ^ 2 ≤ η ^ 2 := by
    simpa [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hφ_err
  have hsqrt_err : Real.sqrt (∫ y, (f y - φ y) ^ 2) ≤ η := by
    calc Real.sqrt (∫ y, (f y - φ y) ^ 2) ≤ Real.sqrt (η ^ 2) := Real.sqrt_le_sqrt hφ_err2
      _ = η := Real.sqrt_sq hηpos.le
  have hφ_norm : Real.sqrt (∫ y, φ y ^ 2) ≤ Real.sqrt (∫ y, f y ^ 2) + η := by
    have htri : ∫ y, φ y ^ 2 ≤
        (Real.sqrt (∫ y, f y ^ 2) + Real.sqrt (∫ y, (f y - φ y) ^ 2)) ^ 2 := by
      have hle : ∀ y, φ y ^ 2 ≤ (f y ^ 2 + 2 * (|f y| * |f y - φ y|)) + (f y - φ y) ^ 2 := by
        intro y
        have h1 : |φ y| ≤ |f y| + |f y - φ y| := by
          calc |φ y| = |f y - (f y - φ y)| := by ring_nf
            _ ≤ |f y| + |f y - φ y| := abs_sub _ _
        nlinarith [sq_abs (φ y), sq_abs (f y), sq_abs (f y - φ y), abs_nonneg (φ y),
          abs_nonneg (f y), abs_nonneg (f y - φ y)]
      have hi_mid : Integrable (fun y => |f y| * |f y - φ y|) volume :=
        hf2.norm.integrable_mul (hf2.sub hφ_mem).norm
      have hi_left : Integrable (fun y => f y ^ 2 + 2 * (|f y| * |f y - φ y|)) volume :=
        hf2.integrable_sq.add (hi_mid.const_mul 2)
      have hi_err : Integrable (fun y => (f y - φ y) ^ 2) volume :=
        (hf2.sub hφ_mem).integrable_sq
      have hi_rhs : Integrable (fun y => (f y ^ 2 + 2 * (|f y| * |f y - φ y|)) + (f y - φ y) ^ 2) volume :=
        hi_left.add hi_err
      have hint_le : ∫ y, φ y ^ 2 ≤
          (∫ y, f y ^ 2) + 2 * (∫ y, |f y| * |f y - φ y|) + (∫ y, (f y - φ y) ^ 2) := by
        calc ∫ y, φ y ^ 2
            ≤ ∫ y, ((f y ^ 2 + 2 * (|f y| * |f y - φ y|)) + (f y - φ y) ^ 2) :=
              integral_mono hφ_mem.integrable_sq hi_rhs hle
          _ = _ := by
              rw [integral_add hi_left hi_err,
                integral_add hf2.integrable_sq (hi_mid.const_mul 2), integral_const_mul]
      have hcs := cauchy_schwarz_real hf2 (hf2.sub hφ_mem)
      have hcs_sqrt : ∫ y, |f y| * |f y - φ y| ≤
          Real.sqrt (∫ y, f y ^ 2) * Real.sqrt (∫ y, (f y - φ y) ^ 2) := by
        have h := Real.sqrt_le_sqrt hcs
        rw [Real.sqrt_sq (integral_nonneg fun y => mul_nonneg (abs_nonneg _) (abs_nonneg _)),
          Real.sqrt_mul (integral_nonneg fun y => sq_nonneg _)] at h
        exact h
      have hsq1 : Real.sqrt (∫ y, f y ^ 2) ^ 2 = ∫ y, f y ^ 2 :=
        Real.sq_sqrt (integral_nonneg fun y => sq_nonneg _)
      have hsq2 : Real.sqrt (∫ y, (f y - φ y) ^ 2) ^ 2 = ∫ y, (f y - φ y) ^ 2 :=
        Real.sq_sqrt (integral_nonneg fun y => sq_nonneg _)
      nlinarith
    have hsqrt := Real.sqrt_le_sqrt htri
    rw [Real.sqrt_sq (by positivity)] at hsqrt
    linarith
  have hunif : ∀ h : ℝ, |autocorr f h - autocorr φ h| ≤ ε / 3 := by
    intro h
    have hb := hdiff_bound f φ hf2 hφ_mem h
    have hη1 : η ≤ 1 := min_le_left _ _
    have hsum : Real.sqrt (∫ y, f y ^ 2) + Real.sqrt (∫ y, φ y ^ 2) ≤ 2 * B := by
      dsimp only [B]; linarith
    have hprod : (Real.sqrt (∫ y, f y ^ 2) + Real.sqrt (∫ y, φ y ^ 2)) *
        Real.sqrt (∫ y, (f y - φ y) ^ 2) ≤ 2 * B * η :=
      mul_le_mul hsum hsqrt_err (Real.sqrt_nonneg _) (by positivity)
    have hη2 : η ≤ ε / (6 * B) := min_le_right _ _
    have hfinal : 2 * B * η ≤ ε / 3 := by
      have h1 : 2 * B * η ≤ 2 * B * (ε / (6 * B)) := by gcongr
      have h2 : 2 * B * (ε / (6 * B)) = ε / 3 := by field_simp [hBpos.ne']; ring
      linarith
    exact hb.trans (hprod.trans hfinal)
  have hφ_auto_cont : Continuous (autocorr φ) := by
    obtain ⟨M, hM⟩ := hφ_cont.bounded_above_of_compact_support hφ_supp
    have hφ_int : Integrable φ volume := hφ_cont.integrable_of_hasCompactSupport hφ_supp
    unfold autocorr
    refine continuous_of_dominated (bound := fun y => |φ y| * M) ?_ ?_ (hφ_int.norm.mul_const M) ?_
    · intro h
      exact (hφ_cont.mul (hφ_cont.comp (continuous_const.add continuous_id))).aestronglyMeasurable
    · intro h
      refine Eventually.of_forall fun y => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hM (h + y)) (abs_nonneg _)
    · refine Eventually.of_forall fun y => ?_
      exact continuous_const.mul (hφ_cont.comp (continuous_id.add continuous_const))
  rw [Metric.continuous_iff] at hφ_auto_cont
  obtain ⟨δ, hδ, hδ_bound⟩ := hφ_auto_cont h0 (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun h hh => ?_⟩
  rw [Real.dist_eq]
  have h1 := hunif h
  have h2 := hunif h0
  have h3 : |autocorr φ h - autocorr φ h0| < ε / 3 := by
    simpa [Real.dist_eq] using hδ_bound h hh
  have htri : |autocorr f h - autocorr f h0| ≤
      |autocorr f h - autocorr φ h| + |autocorr φ h - autocorr φ h0| + |autocorr f h0 - autocorr φ h0| := by
    have heq : autocorr f h - autocorr f h0 =
        (autocorr f h - autocorr φ h) + (autocorr φ h - autocorr φ h0) - (autocorr f h0 - autocorr φ h0) := by
      ring
    rw [heq]
    calc |(autocorr f h - autocorr φ h) + (autocorr φ h - autocorr φ h0) - (autocorr f h0 - autocorr φ h0)|
        ≤ |(autocorr f h - autocorr φ h) + (autocorr φ h - autocorr φ h0)| + |autocorr f h0 - autocorr φ h0| :=
          abs_sub _ _
      _ ≤ _ := by gcongr; exact abs_add_le _ _
  linarith

private lemma autocorr_integrable_and_fourier {f : ℝ → ℝ} (hf : Integrable f volume) :
    Integrable (autocorr f) volume ∧
    ∀ ξ : ℝ, ft (fun r => (autocorr f r : ℂ)) ξ = ((‖ft (fun y => (f y : ℂ)) ξ‖ ^ 2 : ℝ) : ℂ) := by
  let e1 : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
    { toFun := fun p => (p.1, p.2 + p.1)
      invFun := fun p => (p.1, p.2 - p.1)
      left_inv := fun p => by ext <;> simp
      right_inv := fun p => by ext <;> simp
      measurable_toFun := measurable_fst.prodMk (measurable_snd.add measurable_fst)
      measurable_invFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst) }
  have hmp1 : MeasurePreserving e1 (volume.prod volume) (volume.prod volume) := by
    refine ⟨e1.measurable, ?_⟩
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply e1.measurable hs, Measure.prod_apply (hs.preimage e1.measurable),
      Measure.prod_apply hs]
    congr 1; ext x
    have hpre : Prod.mk x ⁻¹' (e1 ⁻¹' s) = (fun y : ℝ => y + x) ⁻¹' (Prod.mk x ⁻¹' s) := rfl
    rw [hpre]
    exact (measurePreserving_add_right volume x).measure_preimage
      (hs.preimage measurable_prodMk_left).nullMeasurableSet
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ := (MeasurableEquiv.prodComm).trans e1
  have hmp : MeasurePreserving e (volume.prod volume) (volume.prod volume) :=
    hmp1.comp Measure.measurePreserving_swap
  have hprod_int : Integrable (fun p : ℝ × ℝ => f p.2 * f (p.1 + p.2)) (volume.prod volume) := by
    have hbase : Integrable (fun p : ℝ × ℝ => f p.1 * f p.2) (volume.prod volume) :=
      hf.mul_prod hf
    exact (hmp.integrable_comp_emb e.measurableEmbedding).mpr hbase
  refine ⟨hprod_int.integral_prod_left, fun ξ => ?_⟩
  unfold ft autocorr
  have hjointC : Integrable (fun p : ℝ × ℝ =>
      Complex.exp (-(2 * π * Complex.I * ((ξ * p.1 : ℝ) : ℂ))) * ((f p.2 * f (p.1 + p.2) : ℝ) : ℂ))
      (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ =>
        Complex.exp (-(2 * π * Complex.I * ((ξ * p.1 : ℝ) : ℂ))) * ((f p.2 * f (p.1 + p.2) : ℝ) : ℂ))
        (volume.prod volume) :=
      (by fun_prop : Continuous fun p : ℝ × ℝ =>
        Complex.exp (-(2 * π * Complex.I * ((ξ * p.1 : ℝ) : ℂ)))).aestronglyMeasurable.mul
        (Complex.ofRealCLM.integrable_comp hprod_int).aestronglyMeasurable
    refine hprod_int.norm.mono' hmeas (Eventually.of_forall fun p => ?_)
    rw [norm_mul, Complex.norm_real]
    have hexp : ‖Complex.exp (-(2 * π * Complex.I * ((ξ * p.1 : ℝ) : ℂ)))‖ = 1 := by
      have hrew : -(2 * π * Complex.I * ((ξ * p.1 : ℝ) : ℂ)) =
          ((-(2 * π * (ξ * p.1)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hrew, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, one_mul]
  have hstep1 : ∫ r : ℝ, Complex.exp (-(2 * π * Complex.I * ((ξ * r : ℝ) : ℂ))) *
      ((∫ y : ℝ, f y * f (r + y) : ℝ) : ℂ) =
      ∫ r : ℝ, ∫ y : ℝ, Complex.exp (-(2 * π * Complex.I * ((ξ * r : ℝ) : ℂ))) *
        ((f y * f (r + y) : ℝ) : ℂ) := by
    congr 1; ext r
    rw [← integral_complex_ofReal, ← integral_const_mul]
  rw [hstep1, integral_integral_swap hjointC]
  have hinner : ∀ y : ℝ,
      ∫ r : ℝ, Complex.exp (-(2 * π * Complex.I * ((ξ * r : ℝ) : ℂ))) * ((f y * f (r + y) : ℝ) : ℂ) =
        (Complex.exp (2 * π * Complex.I * ((ξ * y : ℝ) : ℂ)) * (f y : ℂ)) *
          ∫ u : ℝ, Complex.exp (-(2 * π * Complex.I * ((ξ * u : ℝ) : ℂ))) * (f u : ℂ) := by
    intro y
    rw [← MeasureTheory.integral_sub_right_eq_self _ y]
    have hrew : (fun u : ℝ => Complex.exp (-(2 * π * Complex.I * ((ξ * (u - y) : ℝ) : ℂ))) *
        ((f y * f (u - y + y) : ℝ) : ℂ)) =
        fun u : ℝ => (Complex.exp (2 * π * Complex.I * ((ξ * y : ℝ) : ℂ)) * (f y : ℂ)) *
          (Complex.exp (-(2 * π * Complex.I * ((ξ * u : ℝ) : ℂ))) * (f u : ℂ)) := by
      ext u
      rw [sub_add_cancel]
      have hexp : Complex.exp (-(2 * π * Complex.I * ((ξ * (u - y) : ℝ) : ℂ))) =
          Complex.exp (2 * π * Complex.I * ((ξ * y : ℝ) : ℂ)) *
          Complex.exp (-(2 * π * Complex.I * ((ξ * u : ℝ) : ℂ))) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; push_cast; ring
    rw [hrew, integral_const_mul]
  simp_rw [hinner]
  rw [integral_mul_const]
  have hconj : (∫ y : ℝ, Complex.exp (2 * π * Complex.I * ((ξ * y : ℝ) : ℂ)) * (f y : ℂ)) =
      conj (∫ y : ℝ, Complex.exp (-(2 * π * Complex.I * ((ξ * y : ℝ) : ℂ))) * (f y : ℂ)) := by
    rw [← integral_conj]
    congr 1; ext y
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    ring
  rw [hconj, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma wiener_khinchin_real {f : ℝ → ℝ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    Integrable (fun u : ℝ => ‖ft (fun y => (f y : ℂ)) u‖ ^ 2) volume ∧
    ∀ t : ℝ, ft (fun u => ((‖ft (fun y => (f y : ℂ)) u‖ ^ 2 : ℝ) : ℂ)) t = ((autocorr f t : ℝ) : ℂ) := by
  obtain ⟨hauto_int, hauto_ft⟩ := autocorr_integrable_and_fourier hf1
  have hauto_cont : Continuous (autocorr f) := autocorr_continuous hf2
  let g : ℝ → ℂ := fun x => (autocorr f x : ℂ)
  have hg_int : Integrable g volume := Complex.ofRealCLM.integrable_comp hauto_int
  have hg_cont : Continuous g := Complex.continuous_ofReal.comp hauto_cont
  have hFg : ∀ u : ℝ, 𝓕 g u = ((‖ft (fun y => (f y : ℂ)) u‖ ^ 2 : ℝ) : ℂ) := by
    intro u; rw [← ft_eq_fourier]; exact hauto_ft u
  have hft_cont : Continuous (fun u : ℝ => ‖ft (fun y => (f y : ℂ)) u‖ ^ 2) := by
    have h1 : Continuous (𝓕 (fun y : ℝ => (f y : ℂ))) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ (Complex.ofRealCLM.integrable_comp hf1)
    have h2 : (fun u : ℝ => ‖ft (fun y => (f y : ℂ)) u‖ ^ 2) =
        fun u : ℝ => ‖𝓕 (fun y : ℝ => (f y : ℂ)) u‖ ^ 2 := by
      ext u; rw [ft_eq_fourier]
    rw [h2]
    exact h1.norm.pow 2
  have hgauss_eq : ∀ c : ℝ, 0 < c →
      Integrable (fun u : ℝ => Real.exp (-(c⁻¹ * u ^ 2)) * ‖ft (fun y => (f y : ℂ)) u‖ ^ 2) volume ∧
      ((∫ u : ℝ, Real.exp (-(c⁻¹ * u ^ 2)) * ‖ft (fun y => (f y : ℂ)) u‖ ^ 2 : ℝ) : ℂ) =
        ∫ w : ℝ, ((π * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
          Complex.exp (-π ^ 2 * (c : ℂ) * (‖(0 : ℝ) - w‖ : ℂ) ^ 2)) • g w := by
    intro c hc
    have hbound : ∀ u : ℝ, ‖ft (fun y => (f y : ℂ)) u‖ ≤ ∫ y : ℝ, |f y| := by
      intro u
      unfold ft
      calc ‖∫ y : ℝ, Complex.exp (-(2 * π * Complex.I * ((u * y : ℝ) : ℂ))) * (f y : ℂ)‖
          ≤ ∫ y : ℝ, ‖Complex.exp (-(2 * π * Complex.I * ((u * y : ℝ) : ℂ))) * (f y : ℂ)‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ y : ℝ, |f y| := by
            congr 1; ext y
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hexp : ‖Complex.exp (-(2 * π * Complex.I * ((u * y : ℝ) : ℂ)))‖ = 1 := by
              have hrew : -(2 * π * Complex.I * ((u * y : ℝ) : ℂ)) =
                  ((-(2 * π * (u * y)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
              rw [hrew, Complex.norm_exp_ofReal_mul_I]
            rw [hexp, one_mul]
    have hJ : Integrable (fun u : ℝ => Real.exp (-(c⁻¹ * u ^ 2))) volume := by
      simpa [neg_mul] using integrable_exp_neg_mul_sq (inv_pos.mpr hc)
    have hint_real : Integrable (fun u : ℝ => Real.exp (-(c⁻¹ * u ^ 2)) * ‖ft (fun y => (f y : ℂ)) u‖ ^ 2) volume := by
      refine (hJ.mul_const ((∫ y : ℝ, |f y|) ^ 2)).mono'
        ((by fun_prop : Continuous fun u : ℝ => Real.exp (-(c⁻¹ * u ^ 2))).aestronglyMeasurable.mul
          hft_cont.aestronglyMeasurable)
        (Eventually.of_forall fun u => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
      have h1 := hbound u
      have hnn := norm_nonneg (ft (fun y => (f y : ℂ)) u)
      exact mul_le_mul_of_nonneg_left (by nlinarith) (Real.exp_pos _).le
    refine ⟨hint_real, ?_⟩
    have hJ_C : Integrable (fun u : ℝ => Complex.exp (-((c : ℂ)⁻¹) * (‖u‖ : ℂ) ^ 2 +
        2 * π * Complex.I * ((inner ℝ (0 : ℝ) u : ℝ) : ℂ))) volume :=
      GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (by simpa using inv_pos.mpr hc) _ _
    have hswap : ∫ u : ℝ, Complex.exp (-((c : ℂ)⁻¹) * (‖u‖ : ℂ) ^ 2 +
          2 * π * Complex.I * ((inner ℝ (0 : ℝ) u : ℝ) : ℂ)) • 𝓕 g u =
        ∫ w : ℝ, 𝓕 (fun u : ℝ => Complex.exp (-((c : ℂ)⁻¹) * (‖u‖ : ℂ) ^ 2 +
          2 * π * Complex.I * ((inner ℝ (0 : ℝ) u : ℝ) : ℂ))) w • g w := by
      simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
        Real.continuous_fourierChar continuous_inner hJ_C hg_int).symm
    have hlhs : ((∫ u : ℝ, Real.exp (-(c⁻¹ * u ^ 2)) * ‖ft (fun y => (f y : ℂ)) u‖ ^ 2 : ℝ) : ℂ) =
        ∫ u : ℝ, Complex.exp (-((c : ℂ)⁻¹) * (‖u‖ : ℂ) ^ 2 +
          2 * π * Complex.I * ((inner ℝ (0 : ℝ) u : ℝ) : ℂ)) • 𝓕 g u := by
      rw [← integral_complex_ofReal]
      congr 1; ext u
      rw [hFg u, inner_zero_left, Complex.ofReal_zero, mul_zero, add_zero, smul_eq_mul,
        Complex.ofReal_mul, Complex.ofReal_exp]
      congr 2
      rw [← Complex.ofReal_pow, Real.norm_eq_abs, sq_abs]
      push_cast; ring
    rw [hlhs]
    refine hswap.trans ?_
    congr 1; ext w
    have hgf := fourier_gaussian_innerProductSpace' (V := ℝ)
      (b := ((c : ℂ)⁻¹)) (by simpa using inv_pos.mpr hc) (0 : ℝ) w
    rw [hgf]
    congr 2
    · simp
    · simp; ring
  have hlimC := Real.tendsto_integral_gaussian_smul' hg_int (v := (0 : ℝ)) hg_cont.continuousAt
  have hlimR : Tendsto (fun c : ℝ => ∫ u : ℝ, Real.exp (-(c⁻¹ * u ^ 2)) * ‖ft (fun y => (f y : ℂ)) u‖ ^ 2)
      atTop (𝓝 (autocorr f 0)) := by
    have hre := (Complex.continuous_re.tendsto (g 0)).comp hlimC
    have hre' : Tendsto (fun c : ℝ => (∫ w : ℝ, ((π * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
        Complex.exp (-π ^ 2 * (c : ℂ) * (‖(0 : ℝ) - w‖ : ℂ) ^ 2)) • g w).re)
        atTop (𝓝 (autocorr f 0)) := by
      simpa [g, Function.comp_def] using hre
    refine hre'.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    rw [← (hgauss_eq c hc).2, Complex.ofReal_re]
  have hmono_int : ∀ n : ℕ,
      ∫ u : ℝ, Real.exp (-(((n : ℝ) + 1)⁻¹ * u ^ 2)) * ‖ft (fun y => (f y : ℂ)) u‖ ^ 2 ≤ autocorr f 0 := by
    intro n
    have hle_tend : ∀ m : ℕ, n ≤ m →
        ∫ u : ℝ, Real.exp (-(((n : ℝ) + 1)⁻¹ * u ^ 2)) * ‖ft (fun y => (f y : ℂ)) u‖ ^ 2 ≤
        ∫ u : ℝ, Real.exp (-(((m : ℝ) + 1)⁻¹ * u ^ 2)) * ‖ft (fun y => (f y : ℂ)) u‖ ^ 2 := by
      intro m hnm
      refine integral_mono (hgauss_eq _ (by positivity)).1 (hgauss_eq _ (by positivity)).1 fun u => ?_
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      apply Real.exp_le_exp.mpr
      have h1 : ((m : ℝ) + 1)⁻¹ ≤ ((n : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
      nlinarith [sq_nonneg u]
    have hseq : Tendsto (fun m : ℕ => ∫ u : ℝ, Real.exp (-(((m : ℝ) + 1)⁻¹ * u ^ 2)) *
        ‖ft (fun y => (f y : ℂ)) u‖ ^ 2) atTop (𝓝 (autocorr f 0)) :=
      hlimR.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact ge_of_tendsto hseq (eventually_atTop.mpr ⟨n, hle_tend⟩)
  have hL1_sq : Integrable (fun u : ℝ => ‖ft (fun y => (f y : ℂ)) u‖ ^ 2) volume := by
    refine ⟨hft_cont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun u => sq_nonneg _)]
    have hsup : ∀ u : ℝ, ENNReal.ofReal (‖ft (fun y => (f y : ℂ)) u‖ ^ 2) =
        ⨆ n : ℕ, ENNReal.ofReal (Real.exp (-(((n : ℝ) + 1)⁻¹ * u ^ 2)) * ‖ft (fun y => (f y : ℂ)) u‖ ^ 2) := by
      intro u
      have hmono_u : Monotone (fun n : ℕ =>
          ENNReal.ofReal (Real.exp (-(((n : ℝ) + 1)⁻¹ * u ^ 2)) * ‖ft (fun y => (f y : ℂ)) u‖ ^ 2)) := by
        intro a b hab
        apply ENNReal.ofReal_le_ofReal
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        apply Real.exp_le_exp.mpr
        have h1 : ((b : ℝ) + 1)⁻¹ ≤ ((a : ℝ) + 1)⁻¹ :=
          inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
        nlinarith [sq_nonneg u]
      have hlim_u : Tendsto (fun n : ℕ =>
          ENNReal.ofReal (Real.exp (-(((n : ℝ) + 1)⁻¹ * u ^ 2)) * ‖ft (fun y => (f y : ℂ)) u‖ ^ 2))
          atTop (𝓝 (ENNReal.ofReal (‖ft (fun y => (f y : ℂ)) u‖ ^ 2))) := by
        apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hexp : Tendsto (fun n : ℕ => Real.exp (-(((n : ℝ) + 1)⁻¹ * u ^ 2))) atTop (𝓝 1) := by
          have h := Real.continuous_exp.continuousAt.tendsto.comp ((hinv.mul_const (u ^ 2)).neg)
          simpa [Function.comp_def] using h
        simpa using hexp.mul_const (‖ft (fun y => (f y : ℂ)) u‖ ^ 2)
      exact (tendsto_nhds_unique hlim_u (tendsto_atTop_iSup hmono_u))
    simp_rw [hsup]
    rw [lintegral_iSup]
    · refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r := autocorr f 0))
      rw [← ofReal_integral_eq_lintegral_ofReal (hgauss_eq _ (by positivity)).1
        (Eventually.of_forall fun u => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
      exact ENNReal.ofReal_le_ofReal (hmono_int n)
    · intro n
      exact (ENNReal.continuous_ofReal.comp
        ((by fun_prop : Continuous fun u : ℝ => Real.exp (-(((n : ℝ) + 1)⁻¹ * u ^ 2))).mul hft_cont)).measurable
    · intro a b hab u
      apply ENNReal.ofReal_le_ofReal
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      apply Real.exp_le_exp.mpr
      have h1 : ((b : ℝ) + 1)⁻¹ ≤ ((a : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
      nlinarith [sq_nonneg u]
  refine ⟨hL1_sq, fun t => ?_⟩
  have hFg_int : Integrable (𝓕 g) volume := by
    have hrew : 𝓕 g = fun u => ((‖ft (fun y => (f y : ℂ)) u‖ ^ 2 : ℝ) : ℂ) := by
      ext u; exact hFg u
    rw [hrew]
    exact Complex.ofRealCLM.integrable_comp hL1_sq
  have hinv := hg_int.fourierInv_fourier_eq hFg_int (v := t) hg_cont.continuousAt
  have heven : ∀ u : ℝ, ‖ft (fun y => (f y : ℂ)) (-u)‖ ^ 2 = ‖ft (fun y => (f y : ℂ)) u‖ ^ 2 := by
    intro u
    have hconj : ft (fun y => (f y : ℂ)) (-u) = conj (ft (fun y => (f y : ℂ)) u) := by
      unfold ft
      rw [← integral_conj]
      congr 1; ext y
      simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      congr 2
      simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      push_cast; ring
    rw [hconj, Complex.norm_conj]
  rw [ft_eq_fourier]
  have hff : 𝓕 (fun u : ℝ => ((‖ft (fun y => (f y : ℂ)) u‖ ^ 2 : ℝ) : ℂ)) t = 𝓕⁻ (𝓕 g) t := by
    rw [Real.fourierInv_eq_fourier_comp_neg]
    exact congrFun (congrArg (fun h : ℝ → ℂ => 𝓕 h)
      (funext fun u => by rw [hFg (-u), heven u])) t
  rw [hff, hinv]

theorem solution (c R T : ℝ) (hc : 0 < c) (hR : 0 < R) (hT : 0 < T)
    (S0 : ℝ → ℝ → ℝ) (g0 : ℝ → ℝ → ℂ) (hS0 : ∀ x ν, 0 ≤ S0 x ν) (hg0 : ∀ ν, g0 0 ν = 1)
    (hS0int : ∀ ν : ℝ, 0 < ν → Integrable (fun y => S0 y ν))
    (hS0L2 : ∀ ν : ℝ, 0 < ν → MemLp (fun y => S0 y ν) 2)
    (hH0 : ∀ ν : ℝ, 0 < ν → ft (fun y => (S0 y ν : ℂ)) 0 ≠ 0)
    (Pf : ℝ → ℝ) (hP : ∀ y, 0 ≤ Pf y) (hPint : Integrable Pf) (hP1 : ∫ y : ℝ, Pf y = 1)
    (x : ℝ)
    (hjoint : Integrable (fun q : ℝ × ℝ => noiseVariance c R S0 g0 x q.2 *
        conv (fun r => noiseCorrelation c R S0 r q.2) (autocorr Pf) q.1 /
          noiseCorrelation c R S0 0 q.2)
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Set.Ioi 0))))
    (ξ : ℝ) :
    noisePowerSpectrum c R T S0 g0 Pf x ξ =
      ((‖ft (fun y => (Pf y : ℂ)) ξ‖ ^ 2 * T⁻¹ *
        ∫ ν in Set.Ioi (0 : ℝ), 1 / (wavelength c ν * R) *
          ‖ft (fun y => g0 y ν) (x / (wavelength c ν * R))‖ ^ 2 *
            autocorr (fun y => S0 y ν) (wavelength c ν * R * ξ) : ℝ) : ℂ) := by
  have _ := hS0; have _ := hg0; have _ := hP; have _ := hP1; have _ := hT
  obtain ⟨hP2_int, hP2_ft⟩ := autocorr_integrable_and_fourier hPint
  unfold noisePowerSpectrum patchAutocov
  have hjointC : Integrable (fun q : ℝ × ℝ =>
      Complex.exp (-(2 * π * Complex.I * ((ξ * q.1 : ℝ) : ℂ))) *
        ((T⁻¹ * (noiseVariance c R S0 g0 x q.2 *
          conv (fun r => noiseCorrelation c R S0 r q.2) (autocorr Pf) q.1 /
            noiseCorrelation c R S0 0 q.2) : ℝ) : ℂ))
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Set.Ioi 0))) := by
    have hbase := Complex.ofRealCLM.integrable_comp (hjoint.const_mul T⁻¹)
    refine hbase.norm.mono'
      ((by fun_prop : Continuous fun q : ℝ × ℝ =>
        Complex.exp (-(2 * π * Complex.I * ((ξ * q.1 : ℝ) : ℂ)))).aestronglyMeasurable.mul
        hbase.aestronglyMeasurable)
      (Eventually.of_forall fun q => ?_)
    rw [norm_mul]
    have hexp : ‖Complex.exp (-(2 * π * Complex.I * ((ξ * q.1 : ℝ) : ℂ)))‖ = 1 := by
      have hrew : -(2 * π * Complex.I * ((ξ * q.1 : ℝ) : ℂ)) =
          ((-(2 * π * (ξ * q.1)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hrew, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, one_mul]
    exact le_rfl
  have hstep1 : ft (fun r : ℝ =>
      ((T⁻¹ * ∫ ν in Set.Ioi (0 : ℝ), noiseVariance c R S0 g0 x ν *
        conv (fun r' => noiseCorrelation c R S0 r' ν) (autocorr Pf) r /
          noiseCorrelation c R S0 0 ν : ℝ) : ℂ)) ξ =
      ∫ r : ℝ, ∫ ν in Set.Ioi (0 : ℝ),
        Complex.exp (-(2 * π * Complex.I * ((ξ * r : ℝ) : ℂ))) *
          ((T⁻¹ * (noiseVariance c R S0 g0 x ν *
            conv (fun r' => noiseCorrelation c R S0 r' ν) (autocorr Pf) r /
              noiseCorrelation c R S0 0 ν) : ℝ) : ℂ) := by
    unfold ft
    congr 1; ext r
    dsimp only
    rw [← integral_const_mul, ← integral_complex_ofReal, ← integral_const_mul]
  rw [hstep1, integral_integral_swap hjointC]
  have hinner : ∀ ν : ℝ, ν ∈ Set.Ioi (0 : ℝ) →
      ∫ r : ℝ, Complex.exp (-(2 * π * Complex.I * ((ξ * r : ℝ) : ℂ))) *
        ((T⁻¹ * (noiseVariance c R S0 g0 x ν *
          conv (fun r' => noiseCorrelation c R S0 r' ν) (autocorr Pf) r /
            noiseCorrelation c R S0 0 ν) : ℝ) : ℂ) =
      ((‖ft (fun y => (Pf y : ℂ)) ξ‖ ^ 2 * T⁻¹ *
        (1 / (wavelength c ν * R) *
          ‖ft (fun y => g0 y ν) (x / (wavelength c ν * R))‖ ^ 2 *
            autocorr (fun y => S0 y ν) (wavelength c ν * R * ξ)) : ℝ) : ℂ) := by
    intro ν hν
    have hνpos : 0 < ν := hν
    let a : ℝ := wavelength c ν * R
    have ha_pos : 0 < a := mul_pos (div_pos hc hνpos) hR
    obtain ⟨hWK_int, hWK_ft⟩ := wiener_khinchin_real (hS0int ν hνpos) (hS0L2 ν hνpos)
    have hH_int : Integrable (fun r : ℝ => noiseCorrelation c R S0 r ν) volume := by
      unfold noiseCorrelation
      have hrew : (fun r : ℝ => ‖ft (fun y => (S0 y ν : ℂ)) (r / a)‖ ^ 2) =
          fun r : ℝ => ‖ft (fun y => (S0 y ν : ℂ)) (a⁻¹ * r)‖ ^ 2 := by
        ext r; rw [div_eq_inv_mul]
      rw [hrew]
      exact hWK_int.comp_mul_left' (inv_ne_zero ha_pos.ne')
    have hH_ft : ft (fun r : ℝ => (noiseCorrelation c R S0 r ν : ℂ)) ξ =
        ((a * autocorr (fun y => S0 y ν) (a * ξ) : ℝ) : ℂ) := by
      unfold ft noiseCorrelation
      have hrew : (fun r : ℝ => Complex.exp (-(2 * π * Complex.I * ((ξ * r : ℝ) : ℂ))) *
          ((‖ft (fun y => (S0 y ν : ℂ)) (r / a)‖ ^ 2 : ℝ) : ℂ)) =
          fun r : ℝ =>
            Complex.exp (-(2 * π * Complex.I * (((a * ξ) * (a⁻¹ * r) : ℝ) : ℂ))) *
              ((‖ft (fun y => (S0 y ν : ℂ)) (a⁻¹ * r)‖ ^ 2 : ℝ) : ℂ) := by
        ext r
        congr 2
        · congr 2; push_cast; field_simp [ha_pos.ne']
        · rw [div_eq_inv_mul]
      rw [hrew, Measure.integral_comp_mul_left
        (fun u : ℝ => Complex.exp (-(2 * π * Complex.I * (((a * ξ) * u : ℝ) : ℂ))) *
          ((‖ft (fun y => (S0 y ν : ℂ)) u‖ ^ 2 : ℝ) : ℂ)) (a⁻¹)]
      rw [inv_inv, abs_of_pos ha_pos, Complex.real_smul]
      change (a : ℂ) * ft (fun u => ((‖ft (fun y => (S0 y ν : ℂ)) u‖ ^ 2 : ℝ) : ℂ)) (a * ξ) = _
      rw [hWK_ft (a * ξ)]
      push_cast; ring
    have hconv_ft : ft (fun r : ℝ => (conv (fun r' => noiseCorrelation c R S0 r' ν) (autocorr Pf) r : ℂ)) ξ =
        ft (fun r : ℝ => (noiseCorrelation c R S0 r ν : ℂ)) ξ *
          ft (fun r : ℝ => (autocorr Pf r : ℂ)) ξ := by
      have hconv_eq : (fun r : ℝ => (conv (fun r' => noiseCorrelation c R S0 r' ν) (autocorr Pf) r : ℂ)) =
          ((fun r : ℝ => (noiseCorrelation c R S0 r ν : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
            (fun r : ℝ => (autocorr Pf r : ℂ))) := by
        ext r
        change ((∫ y : ℝ, noiseCorrelation c R S0 (r - y) ν * autocorr Pf y : ℝ) : ℂ) =
          ∫ y : ℝ, (noiseCorrelation c R S0 y ν : ℂ) * (autocorr Pf (r - y) : ℂ)
        rw [← integral_complex_ofReal]
        simpa [sub_sub_cancel, Complex.ofReal_mul] using
          (MeasureTheory.integral_sub_left_eq_self
            (fun y : ℝ => (noiseCorrelation c R S0 (r - y) ν : ℂ) * (autocorr Pf y : ℂ)) volume r).symm
      rw [ft_eq_fourier, ft_eq_fourier, ft_eq_fourier, hconv_eq]
      exact Real.fourier_mul_convolution_eq
        (Complex.ofRealCLM.integrable_comp hH_int) (Complex.ofRealCLM.integrable_comp hP2_int) ξ
    have hpull : ∫ r : ℝ, Complex.exp (-(2 * π * Complex.I * ((ξ * r : ℝ) : ℂ))) *
        ((T⁻¹ * (noiseVariance c R S0 g0 x ν *
          conv (fun r' => noiseCorrelation c R S0 r' ν) (autocorr Pf) r /
            noiseCorrelation c R S0 0 ν) : ℝ) : ℂ) =
        ((T⁻¹ * noiseVariance c R S0 g0 x ν / noiseCorrelation c R S0 0 ν : ℝ) : ℂ) *
          ft (fun r : ℝ => (conv (fun r' => noiseCorrelation c R S0 r' ν) (autocorr Pf) r : ℂ)) ξ := by
      unfold ft
      rw [← integral_const_mul]
      congr 1; ext r; push_cast; ring
    rw [hpull, hconv_ft, hH_ft, hP2_ft ξ]
    unfold noiseVariance noiseCorrelation
    have hH0_ne : ‖ft (fun y => (S0 y ν : ℂ)) 0‖ ≠ 0 := norm_ne_zero_iff.mpr (hH0 ν hνpos)
    have h0div : (0 : ℝ) / (wavelength c ν * R) = 0 := zero_div _
    rw [h0div]
    have ha_ne : wavelength c ν * R ≠ 0 := ha_pos.ne'
    have hH0_C : (‖ft (fun y => (S0 y ν : ℂ)) 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH0_ne
    have hlam_C : (wavelength c ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos hc hνpos).ne'
    have hR_C : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    dsimp only [a]
    push_cast
    field_simp [hH0_C, hlam_C, hR_C]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner]
  rw [integral_complex_ofReal]
  congr 1
  rw [integral_const_mul]

