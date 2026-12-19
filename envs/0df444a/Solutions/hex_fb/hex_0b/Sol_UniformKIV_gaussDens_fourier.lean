-- Prove2me | solution 1 for UniformKIV.gaussDens_fourier
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:51:59.567404+00:00
-- url     : https://prove2.me/submissions/d2138fe7-d2f9-49fd-b75b-983aa56a2311

import Mathlib
import Definitions.hex_83.hex_10.Def_UniformKIV_conjugateLaw
import Theorems.hex_6a.hex_51.Thm_BosonicResources_multivariateGaussian_density

open MeasureTheory UniformKIV ProbabilityTheory
open scoped Matrix

namespace Z41

lemma qf_lower {k : ℕ} {D : Matrix (Fin k) (Fin k) ℝ} (hD : D.PosDef) :
    ∃ s : ℝ, 0 < s ∧ ∀ u : EuclideanSpace ℝ (Fin k), s * ‖u‖ ^ 2 ≤ quadForm D u u := by
  have hqc : Continuous fun u : EuclideanSpace ℝ (Fin k) => quadForm D u u := by
    unfold quadForm
    fun_prop
  have hsm : ∀ (c : ℝ) (u : EuclideanSpace ℝ (Fin k)), quadForm D (c • u) (c • u) = c ^ 2 * quadForm D u u := by
    intro c u
    unfold quadForm
    simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  rcases (Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1).eq_empty_or_nonempty with hS | hS
  · refine ⟨1, one_pos, fun u => ?_⟩
    have hu : u = 0 := by
      by_contra hne
      have : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]
      rw [hS] at this; exact this
    subst hu
    simp [quadForm]
  · obtain ⟨u0, hu0, hmin⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin k)) 1).exists_isMinOn hS
      hqc.continuousOn
    have hu0n : ‖u0‖ = 1 := by simpa using hu0
    have hpos : 0 < quadForm D u0 u0 := by
      have hne : WithLp.ofLp u0 ≠ 0 := by
        intro h0
        have : u0 = 0 := by
          have := congrArg (WithLp.toLp 2) h0
          simpa using this
        rw [this, norm_zero] at hu0n; exact zero_ne_one hu0n
      have := hD.dotProduct_mulVec_pos hne
      simpa [quadForm] using this
    refine ⟨quadForm D u0 u0, hpos, fun u => ?_⟩
    rcases eq_or_ne u 0 with rfl | hne
    · simp [quadForm]
    have hn : 0 < ‖u‖ := norm_pos_iff.2 hne
    have hmem : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have h1 := hmin hmem
    simp only [Set.mem_ofPred_eq] at h1
    rw [hsm] at h1
    have h2 : ‖u‖ ^ 2 * (‖u‖⁻¹ ^ 2 * quadForm D u u) = quadForm D u u := by
      field_simp
    calc quadForm D u0 u0 * ‖u‖ ^ 2 ≤ (‖u‖⁻¹ ^ 2 * quadForm D u u) * ‖u‖ ^ 2 := by
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = quadForm D u u := by rw [mul_comm]; exact h2

lemma gaussDens_nonneg {k : ℕ} (D : Matrix (Fin k) (Fin k) ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    0 ≤ gaussDens D x := by
  unfold gaussDens; positivity

lemma gaussDens_cont {k : ℕ} (D : Matrix (Fin k) (Fin k) ℝ) : Continuous (gaussDens D) := by
  unfold gaussDens quadForm
  fun_prop

lemma mvg_eq {k : ℕ} {D : Matrix (Fin k) (Fin k) ℝ} (hD : D.PosDef) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) D =
      (volume : Measure (EuclideanSpace ℝ (Fin k))).withDensity
        (fun x => ENNReal.ofReal (gaussDens D x)) := by
  rw [BosonicResources.multivariateGaussian_density 0 D hD]
  congr 1
  funext x
  congr 1
  unfold gaussDens quadForm
  simp only [Fintype.card_fin, WithLp.ofLp_zero, sub_zero]
  rw [div_eq_mul_inv, one_div, mul_comm]
  congr 2
  all_goals first | ring | simp

/-- Integration against the multivariate Gaussian = integration against its density. -/
lemma integral_mvg {k : ℕ} {D : Matrix (Fin k) (Fin k) ℝ} (hD : D.PosDef)
    (h : EuclideanSpace ℝ (Fin k) → ℂ) :
    ∫ x, h x ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) D) =
      ∫ x, (gaussDens D x : ℂ) * h x := by
  rw [mvg_eq hD, integral_withDensity_eq_integral_toReal_smul
    ((gaussDens_cont D).measurable.ennreal_ofReal)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  funext x
  rw [ENNReal.toReal_ofReal (gaussDens_nonneg D x), Complex.real_smul]

lemma gaussDens_integrable {k : ℕ} {D : Matrix (Fin k) (Fin k) ℝ} (hD : D.PosDef) :
    Integrable (fun x => (gaussDens D x : ℂ)) := by
  have hprob : IsProbabilityMeasure (multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) D) := by
    infer_instance
  have hi : Integrable (fun x => gaussDens D x) := by
    have hlin : ∫⁻ x, ENNReal.ofReal (gaussDens D x) = 1 := by
      have := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin k)) => μ Set.univ) (mvg_eq hD)
      simp only [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
      exact this.symm
    refine ⟨(gaussDens_cont D).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (gaussDens_nonneg D)), hlin]
    exact ENNReal.one_lt_top
  exact hi.ofReal

end Z41

namespace Z41

open Complex in
lemma qf_smul' {k : ℕ} (D : Matrix (Fin k) (Fin k) ℝ) (c : ℝ) (u : EuclideanSpace ℝ (Fin k)) :
    quadForm D (c • u) (c • u) = c ^ 2 * quadForm D u u := by
  unfold quadForm
  simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

lemma fourier_gauss {k : ℕ} {D : Matrix (Fin k) (Fin k) ℝ} (hD : D.PosDef)
    (w : EuclideanSpace ℝ (Fin k)) :
    FourierTransform.fourier (fun v => (gaussDens D v : ℂ)) w =
      ((Real.exp (-(2 * Real.pi) ^ 2 * quadForm D w w / 2) : ℝ) : ℂ) := by
  rw [Real.fourier_eq']
  have h1 := charFun_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin k))) hD.posSemidef
    ((-(2 * Real.pi)) • w)
  rw [charFun_apply, integral_mvg hD] at h1
  have e1 : (fun v : EuclideanSpace ℝ (Fin k) =>
      Complex.exp (↑(-2 * Real.pi * inner ℝ v w) * Complex.I) • (gaussDens D v : ℂ)) =
      fun v => (gaussDens D v : ℂ) *
        Complex.exp (↑(inner ℝ v ((-(2 * Real.pi)) • w)) * Complex.I) := by
    funext v
    rw [smul_eq_mul, mul_comm, inner_smul_right]
    congr 3
    push_cast
    ring
  rw [e1, h1]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  rw [Complex.ofReal_exp]
  congr 1
  have := qf_smul' D (-(2 * Real.pi)) w
  unfold quadForm at this ⊢
  push_cast
  rw [this]
  push_cast
  ring

end Z41

namespace Z41

lemma integrable_exp_sq {k : ℕ} {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : EuclideanSpace ℝ (Fin k) => Real.exp (-b * ‖v‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := EuclideanSpace ℝ (Fin k)) (b := (b : ℂ))
    (by simpa using hb) 0 0).norm
  refine h.congr (Filter.Eventually.of_forall fun v => ?_)
  simp only [zero_mul, add_zero]
  rw [show -(b : ℂ) * (‖v‖ : ℂ) ^ 2 = ((-b * ‖v‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_ofReal]

lemma integrable_exp_qf {k : ℕ} {D : Matrix (Fin k) (Fin k) ℝ} (hD : D.PosDef) {c : ℝ} (hc : 0 < c) :
    Integrable (fun v : EuclideanSpace ℝ (Fin k) => Real.exp (-c * quadForm D v v)) := by
  obtain ⟨s, hs, hlow⟩ := qf_lower hD
  refine (integrable_exp_sq (k := k) (mul_pos hc hs)).mono' ?_ (Filter.Eventually.of_forall fun v => ?_)
  · exact (Real.continuous_exp.comp (continuous_const.mul (by unfold quadForm; fun_prop))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.2
    have := hlow v
    nlinarith

end Z41

open Z41 in
/-- Fourier representation of the centred Gaussian density with a positive definite covariance. -/
theorem solution {k : ℕ} {D : Matrix (Fin k) (Fin k) ℝ} (hD : D.PosDef)
    (x : EuclideanSpace ℝ (Fin k)) :
    ((gaussDens D x : ℝ) : ℂ) = (((2 * Real.pi) ^ k : ℝ) : ℂ)⁻¹ *
      ∫ t : EuclideanSpace ℝ (Fin k),
        Complex.exp (-((inner ℝ t x : ℝ) : ℂ) * Complex.I) *
          ((Real.exp (-quadForm D t t / 2) : ℝ) : ℂ) := by
  set f : EuclideanSpace ℝ (Fin k) → ℂ := fun v => (gaussDens D v : ℂ) with hf
  have hFf : FourierTransform.fourier f =
      fun w => ((Real.exp (-(2 * Real.pi) ^ 2 * quadForm D w w / 2) : ℝ) : ℂ) :=
    funext (fourier_gauss hD)
  have hint : Integrable (FourierTransform.fourier f) := by
    rw [hFf]
    have h := (integrable_exp_qf hD (c := (2 * Real.pi) ^ 2 / 2) (by positivity)).ofReal (𝕜 := ℂ)
    refine h.congr (Filter.Eventually.of_forall fun v => ?_)
    simp only
    congr 2
    ring
  have hcont : Continuous f := Complex.continuous_ofReal.comp (gaussDens_cont D)
  have hinv := congrFun (hcont.fourierInv_fourier_eq (gaussDens_integrable hD) hint) x
  rw [Real.fourierInv_eq', hFf] at hinv
  simp only [hf] at hinv
  rw [← hinv]
  set G : EuclideanSpace ℝ (Fin k) → ℂ := fun w => Complex.exp (↑(2 * Real.pi * inner ℝ w x) * Complex.I) •
      ((Real.exp (-(2 * Real.pi) ^ 2 * quadForm D w w / 2) : ℝ) : ℂ) with hG
  have hsub := Measure.integral_comp_smul (μ := (volume : Measure (EuclideanSpace ℝ (Fin k)))) G (-(2 * Real.pi)⁻¹)
  rw [finrank_euclideanSpace_fin] at hsub
  have hpi : 0 < 2 * Real.pi := by positivity
  have habs : |((-(2 * Real.pi)⁻¹) ^ k)⁻¹| = (2 * Real.pi) ^ k := by
    rw [abs_inv, abs_pow, abs_neg, abs_inv, abs_of_pos hpi, inv_pow, inv_inv]
  rw [habs] at hsub
  have hG2 : (fun t => G ((-(2 * Real.pi)⁻¹) • t)) = fun t =>
      Complex.exp (-((inner ℝ t x : ℝ) : ℂ) * Complex.I) *
          ((Real.exp (-quadForm D t t / 2) : ℝ) : ℂ) := by
    funext t
    simp only [hG, smul_eq_mul, inner_smul_left, qf_smul']
    congr 2
    · have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      simp only [starRingEnd_apply, star_trivial]
      push_cast
      field_simp
    · congr 1
      field_simp
  rw [hG2] at hsub
  rw [hsub, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (by positivity), Complex.ofReal_one, one_mul]
