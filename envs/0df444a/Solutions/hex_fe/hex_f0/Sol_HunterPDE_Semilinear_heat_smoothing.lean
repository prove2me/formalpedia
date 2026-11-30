-- Prove2me | solution 1 for HunterPDE.Semilinear.heat_smoothing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T10:47:54.373769+00:00
-- url     : https://prove2.me/submissions/a58f7780-0f8f-4aa4-bf33-a6badd54436d

import Mathlib
import Definitions.hex_3d.hex_f0.Def_HunterPDE_Semilinear_SobolevHs
import Definitions.hex_05.hex_17.Def_HunterPDE_Semilinear_HeatSemigroup
import Definitions.hex_29.hex_c6.Def_HunterPDE_Semilinear_MildSolution

/-! ## Part: Basic -/
section

open MeasureTheory
open scoped ENNReal FourierTransform

namespace HunterPDE.Semilinear

/-- the Fourier weight in Mathlib's normalization -/
noncomputable def wt (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ := 1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2

lemma wt_pos (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) : 0 < wt n ξ := by
  unfold wt; positivity

lemma one_le_wt (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) : 1 ≤ wt n ξ := by
  unfold wt; have := sq_nonneg ‖ξ‖; nlinarith [Real.pi_pos]

lemma continuous_wt (n : ℕ) : Continuous (wt n) := by
  unfold wt; fun_prop

lemma lintegral_comp_inv_two_pi_smul (n : ℕ) (φ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (hφ : Measurable φ) :
    ∫⁻ k, φ ((2 * Real.pi)⁻¹ • k) = ENNReal.ofReal ((2 * Real.pi) ^ n) * ∫⁻ ξ, φ ξ := by
  have hr : (2 * Real.pi)⁻¹ ≠ 0 := by positivity
  rw [← lintegral_map hφ (by fun_prop), Measure.map_addHaar_smul _ hr, lintegral_smul_measure]
  congr 1
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  rw [inv_pow, abs_of_pos (by positivity), inv_inv]

theorem hsNorm_eq_lintegral (n : ℕ) (s : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (hf : MemLp f 2 volume) :
    hsNorm n s f = (∫⁻ ξ, ENNReal.ofReal (wt n ξ ^ s) *
      ‖Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ (hf.toLp f) ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  rw [hsNorm, dif_pos hf]
  congr 1
  set G := Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ (hf.toLp f)
  have hGm : Measurable (G : EuclideanSpace ℝ (Fin n) → ℂ) := (Lp.stronglyMeasurable G).measurable
  set φ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun ξ => ENNReal.ofReal (wt n ξ ^ s) * ‖G ξ‖ₑ ^ 2
  have hφm : Measurable φ := by
    exact (ENNReal.measurable_ofReal.comp ((continuous_wt n).measurable.pow_const s)).mul
      (hGm.enorm.pow_const 2)
  have key : ∀ k : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal ((1 + ‖k‖ ^ 2) ^ s) * ‖fourierL2 n (hf.toLp f) k‖ₑ ^ 2 =
        ENNReal.ofReal ((((2 * Real.pi) ^ n)⁻¹) ^ 2) * φ ((2 * Real.pi)⁻¹ • k) := by
    intro k
    simp only [fourierL2, φ, G]
    rw [enorm_mul, mul_pow]
    have h1 : wt n ((2 * Real.pi)⁻¹ • k) = 1 + ‖k‖ ^ 2 := by
      simp only [wt, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos Real.two_pi_pos]
      field_simp
      ring
    rw [h1]
    have h2 : ‖((((2 * Real.pi) ^ n)⁻¹ : ℝ) : ℂ)‖ₑ ^ 2 =
        ENNReal.ofReal ((((2 * Real.pi) ^ n)⁻¹) ^ 2) := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        ← ENNReal.ofReal_pow (by positivity)]
    rw [h2]
    ring
  simp_rw [key]
  rw [lintegral_const_mul, lintegral_comp_inv_two_pi_smul n φ hφm]
  swap
  · exact hφm.comp (measurable_const_smul _)
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  have : (2 * Real.pi) ^ n * (((2 * Real.pi) ^ n)⁻¹) ^ 2 * (2 * Real.pi) ^ n = 1 := by
    have : (2 * Real.pi) ^ n ≠ 0 := by positivity
    field_simp
  rw [this, ENNReal.ofReal_one, one_mul]


lemma enorm_ofReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ)‖ₑ = ENNReal.ofReal r := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr]

/-- shorthand for Mathlib's L² Fourier transform on ℝⁿ -/
noncomputable abbrev FT (n : ℕ) := Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ

/-- weighted Fourier transform `w^{s/2} 𝓕F` -/
noncomputable def wF (n : ℕ) (s : ℝ) (F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((wt n ξ ^ (s / 2) : ℝ) : ℂ) * FT n F ξ

lemma eLpNorm_two_eq (n : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℂ) :
    eLpNorm g 2 volume = (∫⁻ ξ, ‖g ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp

theorem hsNorm_eq_eLpNorm (n : ℕ) (s : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (hf : MemLp f 2 volume) :
    hsNorm n s f = eLpNorm (wF n s (hf.toLp f)) 2 volume := by
  rw [hsNorm_eq_lintegral n s f hf, eLpNorm_two_eq]
  congr 1
  apply lintegral_congr
  intro ξ
  simp only [wF]
  rw [enorm_mul, mul_pow, enorm_ofReal_of_nonneg (by have := wt_pos n ξ; positivity),
    ← ENNReal.ofReal_pow (by have := wt_pos n ξ; positivity),
    ← Real.rpow_natCast, ← Real.rpow_mul (wt_pos n ξ).le]
  norm_num

lemma hsNorm_of_not_memLp (n : ℕ) (s : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (hf : ¬ MemLp f 2 volume) : hsNorm n s f = ⊤ := by
  rw [hsNorm, dif_neg hf]

lemma hsNorm_congr_ae (n : ℕ) (s : ℝ) {f g : EuclideanSpace ℝ (Fin n) → ℂ} (h : f =ᵐ[volume] g) :
    hsNorm n s f = hsNorm n s g := by
  by_cases hf : MemLp f 2 volume
  · have hg : MemLp g 2 volume := hf.ae_eq h
    rw [hsNorm_eq_eLpNorm n s f hf, hsNorm_eq_eLpNorm n s g hg]
    have : hf.toLp f = hg.toLp g := (MemLp.toLp_eq_toLp_iff hf hg).2 h
    rw [this]
  · have hg : ¬ MemLp g 2 volume := fun hg => hf (hg.ae_eq h.symm)
    rw [hsNorm_of_not_memLp n s f hf, hsNorm_of_not_memLp n s g hg]

/-- Plancherel: `‖𝓕F‖₂ = ‖F‖₂` at the level of `eLpNorm`. -/
lemma eLpNorm_FT (n : ℕ) (F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    eLpNorm (FT n F) 2 volume = eLpNorm F 2 volume := by
  have h1 := Lp.enorm_def (FT n F)
  have h2 := Lp.enorm_def F
  rw [← h1, ← h2]
  simp only [enorm_eq_nnnorm]
  congr 1
  ext
  simp

lemma eLpNorm_le_hsNorm (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    eLpNorm f 2 volume ≤ hsNorm n s f := by
  by_cases hf : MemLp f 2 volume
  · rw [hsNorm_eq_eLpNorm n s f hf]
    have : eLpNorm f 2 volume = eLpNorm (FT n (hf.toLp f)) 2 volume := by
      rw [eLpNorm_FT]; exact (eLpNorm_congr_ae hf.coeFn_toLp).symm
    rw [this]
    apply eLpNorm_mono
    intro ξ
    simp only [wF, norm_mul, Complex.norm_real]
    have h1 : 1 ≤ ‖wt n ξ ^ (s / 2)‖ := by
      rw [Real.norm_of_nonneg (by have := wt_pos n ξ; positivity)]
      exact Real.one_le_rpow (one_le_wt n ξ) (by linarith)
    nlinarith [norm_nonneg (FT n (hf.toLp f) ξ)]
  · rw [hsNorm_of_not_memLp n s f hf]; exact le_top

lemma wF_add (n : ℕ) (s : ℝ) (F G : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    wF n s (F + G) =ᵐ[volume] wF n s F + wF n s G := by
  have : (FT n (F + G) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] FT n F + FT n G := by
    rw [map_add]; exact Lp.coeFn_add _ _
  filter_upwards [this] with ξ hξ
  simp only [wF, Pi.add_apply, hξ, mul_add]

lemma wF_sub (n : ℕ) (s : ℝ) (F G : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    wF n s (F - G) =ᵐ[volume] wF n s F - wF n s G := by
  have : (FT n (F - G) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] FT n F - FT n G := by
    rw [map_sub]; exact Lp.coeFn_sub _ _
  filter_upwards [this] with ξ hξ
  simp only [wF, Pi.sub_apply, hξ, mul_sub]

lemma aestronglyMeasurable_wF (n : ℕ) (s : ℝ)
    (F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    AEStronglyMeasurable (wF n s F) volume := by
  apply AEStronglyMeasurable.mul
  · exact (Complex.continuous_ofReal.comp ((continuous_wt n).rpow_const
      (fun ξ => Or.inl (wt_pos n ξ).ne'))).aestronglyMeasurable
  · exact (Lp.aestronglyMeasurable _)

lemma hsNorm_add_le (n : ℕ) (s : ℝ) (f g : EuclideanSpace ℝ (Fin n) → ℂ) :
    hsNorm n s (f + g) ≤ hsNorm n s f + hsNorm n s g := by
  by_cases hf : MemLp f 2 volume
  · by_cases hg : MemLp g 2 volume
    · have hfg := hf.add hg
      rw [hsNorm_eq_eLpNorm n s f hf, hsNorm_eq_eLpNorm n s g hg, hsNorm_eq_eLpNorm n s _ hfg]
      have : hfg.toLp (f + g) = hf.toLp f + hg.toLp g := MemLp.toLp_add hf hg
      rw [this, eLpNorm_congr_ae (wF_add n s _ _)]
      exact eLpNorm_add_le (aestronglyMeasurable_wF n s _) (aestronglyMeasurable_wF n s _)
        (by norm_num)
    · rw [hsNorm_of_not_memLp n s g hg]; simp
  · rw [hsNorm_of_not_memLp n s f hf]; simp

lemma hsNorm_neg (n : ℕ) (s : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    hsNorm n s (-f) = hsNorm n s f := by
  by_cases hf : MemLp f 2 volume
  · have hf' := hf.neg
    rw [hsNorm_eq_eLpNorm n s f hf, hsNorm_eq_eLpNorm n s _ hf']
    have : hf'.toLp (-f) = - hf.toLp f := MemLp.toLp_neg hf
    rw [this, ← eLpNorm_neg (wF n s (hf.toLp f))]
    apply eLpNorm_congr_ae
    have h0 : (FT n (- hf.toLp f) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] - FT n (hf.toLp f) := by
      rw [map_neg]; exact Lp.coeFn_neg _
    filter_upwards [h0] with ξ hξ
    simp only [wF, Pi.neg_apply, hξ, mul_neg]
  · have hf' : ¬ MemLp (-f) 2 volume := fun h => hf (by simpa using h.neg)
    rw [hsNorm_of_not_memLp n s f hf, hsNorm_of_not_memLp n s _ hf']

lemma hsNorm_sub_le (n : ℕ) (s : ℝ) (f g : EuclideanSpace ℝ (Fin n) → ℂ) :
    hsNorm n s (f - g) ≤ hsNorm n s f + hsNorm n s g := by
  rw [sub_eq_add_neg]
  exact (hsNorm_add_le n s f (-g)).trans (by rw [hsNorm_neg])

lemma hsNormReal_eq (n : ℕ) (s : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    hsNormReal n s f = hsNorm n s (fun x => (f x : ℂ)) := rfl

lemma hsNormReal_add_le (n : ℕ) (s : ℝ) (f g : EuclideanSpace ℝ (Fin n) → ℝ) :
    hsNormReal n s (f + g) ≤ hsNormReal n s f + hsNormReal n s g := by
  simp only [hsNormReal]
  have : (fun x => ((f + g) x : ℂ)) = (fun x => (f x : ℂ)) + (fun x => (g x : ℂ)) := by
    ext x; simp
  rw [this]; exact hsNorm_add_le n s _ _

lemma hsNormReal_sub_le (n : ℕ) (s : ℝ) (f g : EuclideanSpace ℝ (Fin n) → ℝ) :
    hsNormReal n s (f - g) ≤ hsNormReal n s f + hsNormReal n s g := by
  simp only [hsNormReal]
  have : (fun x => ((f - g) x : ℂ)) = (fun x => (f x : ℂ)) - (fun x => (g x : ℂ)) := by
    ext x; simp
  rw [this]; exact hsNorm_sub_le n s _ _

lemma hsNormReal_neg (n : ℕ) (s : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    hsNormReal n s (-f) = hsNormReal n s f := by
  simp only [hsNormReal]
  have : (fun x => ((-f) x : ℂ)) = - (fun x => (f x : ℂ)) := by ext x; simp
  rw [this, hsNorm_neg]

end HunterPDE.Semilinear

end

/-! ## Part: Fourier -/
section

open MeasureTheory SchwartzMap
open scoped ENNReal FourierTransform ContDiff

namespace HunterPDE.Semilinear

variable {n : ℕ}

/-- testing an L2 function against a smooth compactly supported function is evaluating the
associated tempered distribution -/
lemma integral_smul_Lp_eq (K : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g))
    (hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g)) :
    ∫ x, g x • K x = (K : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) (hg₁.toSchwartzMap hg₂) := by
  rw [Lp.toTemperedDistribution_apply]
  rfl

lemma continuous_fourierInv_of_integrable {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (h1 : Integrable φ) : Continuous (𝓕⁻ φ) := by
  rw [← Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.2 h1)]
  exact BoundedContinuousFunction.continuous _

lemma continuous_fourier_of_integrable {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (h1 : Integrable φ) : Continuous (𝓕 φ) := by
  rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.2 h1)]
  exact BoundedContinuousFunction.continuous _

/-- multiplication formula for the inverse Fourier transform -/
lemma integral_fourierInv_smul_eq_of_integrable (ψ φ : EuclideanSpace ℝ (Fin n) → ℂ)
    (hψ : Integrable ψ) (hφ : Integrable φ) :
    ∫ ξ, 𝓕⁻ ψ ξ • φ ξ = ∫ x, ψ x • 𝓕⁻ φ x := by
  have := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -innerₗ (EuclideanSpace ℝ (Fin n)))
    (e := Real.fourierChar) (μ := volume) (ν := volume) Real.continuous_fourierChar
    (by exact continuous_inner.neg) hψ hφ
  have h2 : (-innerₗ (EuclideanSpace ℝ (Fin n))).flip = -innerₗ _ := by
    ext x y; simp [real_inner_comm]
  rw [h2] at this
  exact this

lemma integral_fourier_smul_eq_of_integrable (ψ φ : EuclideanSpace ℝ (Fin n) → ℂ)
    (hψ : Integrable ψ) (hφ : Integrable φ) :
    ∫ ξ, 𝓕 ψ ξ • φ ξ = ∫ x, ψ x • 𝓕 φ x := by
  have := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (EuclideanSpace ℝ (Fin n)))
    (e := Real.fourierChar) (μ := volume) (ν := volume) Real.continuous_fourierChar
    (by exact continuous_inner) hψ hφ
  have h2 : (innerₗ (EuclideanSpace ℝ (Fin n))).flip = innerₗ _ := by
    ext x y; simp [real_inner_comm]
  rw [h2] at this
  exact this

/-- The L² inverse Fourier transform of an `L¹ ∩ L²` function is given by the integral. -/
theorem FT_symm_toLp_ae (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h1 : Integrable φ)
    (h2 : MemLp φ 2 volume) :
    ((FT n).symm (h2.toLp φ) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] 𝓕⁻ φ := by
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp _).locallyIntegrable (by norm_num)
  · exact (continuous_fourierInv_of_integrable h1).locallyIntegrable
  intro g hg hgc
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  set ψ := hg₁.toSchwartzMap hg₂
  rw [integral_smul_Lp_eq _ g hg₁ hg₂]
  have e1 : ((FT n).symm (h2.toLp φ) : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) =
      𝓕⁻ ((h2.toLp φ : Lp ℂ 2 volume) : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
    rw [Lp.fourierInv_toTemperedDistribution_eq]; rfl
  rw [e1, TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply]
  have e2 : ∫ x, (𝓕⁻ ψ) x • (h2.toLp φ : EuclideanSpace ℝ (Fin n) → ℂ) x =
      ∫ x, (𝓕⁻ (ψ : EuclideanSpace ℝ (Fin n) → ℂ)) x • φ x := by
    rw [SchwartzMap.fourierInv_coe]
    apply integral_congr_ae
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx]
  rw [e2, integral_fourierInv_smul_eq_of_integrable _ _ ψ.integrable h1]
  rfl

theorem FT_toLp_ae (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h1 : Integrable φ)
    (h2 : MemLp φ 2 volume) :
    (FT n (h2.toLp φ) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] 𝓕 φ := by
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp _).locallyIntegrable (by norm_num)
  · exact (continuous_fourier_of_integrable h1).locallyIntegrable
  intro g hg hgc
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  set ψ := hg₁.toSchwartzMap hg₂
  rw [integral_smul_Lp_eq _ g hg₁ hg₂]
  have e1 : (FT n (h2.toLp φ) : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) =
      𝓕 ((h2.toLp φ : Lp ℂ 2 volume) : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
    rw [Lp.fourier_toTemperedDistribution_eq]; rfl
  rw [e1, TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
  have e2 : ∫ x, (𝓕 ψ) x • (h2.toLp φ : EuclideanSpace ℝ (Fin n) → ℂ) x =
      ∫ x, (𝓕 (ψ : EuclideanSpace ℝ (Fin n) → ℂ)) x • φ x := by
    rw [SchwartzMap.fourier_coe]
    apply integral_congr_ae
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx]
  rw [e2, integral_fourier_smul_eq_of_integrable _ _ ψ.integrable h1]
  rfl

end HunterPDE.Semilinear

end

/-! ## Part: Embed -/
section

open MeasureTheory SchwartzMap Filter
open scoped ENNReal FourierTransform ContDiff Topology

namespace HunterPDE.Semilinear

variable {n : ℕ}

/-- `w^{-s/2}` as a complex function -/
noncomputable def wneg (n : ℕ) (s : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((wt n ξ ^ (-s / 2) : ℝ) : ℂ)

lemma continuous_wneg (s : ℝ) : Continuous (wneg n s) := by
  unfold wneg
  exact Complex.continuous_ofReal.comp ((continuous_wt n).rpow_const
      (fun ξ => Or.inl (wt_pos n ξ).ne'))

lemma memLp_wneg {s : ℝ} (hs : (n : ℝ) / 2 < s) : MemLp (wneg n s) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (continuous_wneg s).aestronglyMeasurable]
  have hint := integrable_rpow_neg_one_add_norm_sq (E := EuclideanSpace ℝ (Fin n))
    (μ := volume) (r := 2 * s) (by simp; linarith)
  refine hint.mono' ?_ (Eventually.of_forall fun ξ => ?_)
  · exact ((continuous_wneg s).norm.pow 2).aestronglyMeasurable
  · have hw := wt_pos n ξ
    simp only [wneg, Complex.norm_real, norm_pow, norm_norm]
    rw [Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hw.le]
    have h1 : 1 + ‖ξ‖ ^ 2 ≤ wt n ξ := by
      unfold wt
      have : (1:ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      nlinarith [sq_nonneg ‖ξ‖]
    have : -(2 * s) / 2 = -s / 2 * ((2 : ℕ) : ℝ) := by push_cast; ring
    rw [this]
    have hs0 : 0 < s := by
      have : (0 : ℝ) ≤ n / 2 := by positivity
      linarith
    exact Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by nlinarith)

lemma FT_eq_wneg_mul_wF (s : ℝ) (F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (FT n F : EuclideanSpace ℝ (Fin n) → ℂ) = wneg n s • wF n s F := by
  ext ξ
  show _ = wneg n s ξ * wF n s F ξ
  unfold wneg wF
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (wt_pos n ξ),
    show -s / 2 + s / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_mul]

/-- The Fourier transform of an `Hˢ` function, `s > n/2`, is integrable. -/
lemma integrable_FT_of_hsNorm {s : ℝ} (hs : (n : ℝ) / 2 < s) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (hf : MemLp f 2 volume) (hfin : hsNorm n s f < ⊤) :
    Integrable (FT n (hf.toLp f)) volume ∧
      eLpNorm (FT n (hf.toLp f)) 1 volume ≤ eLpNorm (wneg n s) 2 volume * hsNorm n s f := by
  rw [hsNorm_eq_eLpNorm n s f hf] at hfin ⊢
  have hle : eLpNorm (FT n (hf.toLp f)) 1 volume ≤ eLpNorm (wneg n s) 2 volume *
      eLpNorm (wF n s (hf.toLp f)) 2 volume := by
    rw [FT_eq_wneg_mul_wF s]
    exact eLpNorm_smul_le_mul_eLpNorm (aestronglyMeasurable_wF n s _)
      (continuous_wneg s).aestronglyMeasurable
  refine ⟨?_, hle⟩
  rw [← memLp_one_iff_integrable]
  refine ⟨Lp.aestronglyMeasurable _, hle.trans_lt (ENNReal.mul_lt_top (memLp_wneg hs).2 hfin)⟩

/-- Fourier inversion for `Hˢ` functions, `s > n/2`. -/
lemma ae_eq_fourierInv_of_hsNorm {s : ℝ} (hs : (n : ℝ) / 2 < s)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (hf : MemLp f 2 volume) (hfin : hsNorm n s f < ⊤) :
    f =ᵐ[volume] 𝓕⁻ (FT n (hf.toLp f) : EuclideanSpace ℝ (Fin n) → ℂ) := by
  have h1 := (integrable_FT_of_hsNorm hs f hf hfin).1
  have h2 : MemLp (FT n (hf.toLp f) : EuclideanSpace ℝ (Fin n) → ℂ) 2 volume := Lp.memLp _
  have := FT_symm_toLp_ae _ h1 h2
  rw [Lp.toLp_coeFn, LinearIsometryEquiv.symm_apply_apply] at this
  exact hf.coeFn_toLp.symm.trans this

/-- Sobolev embedding `Hˢ ⊂ L^∞` for `s > n/2`. -/
theorem eLpNorm_top_le_hsNorm {s : ℝ} (hs : (n : ℝ) / 2 < s) (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    eLpNorm f ⊤ volume ≤ eLpNorm (wneg n s) 2 volume * hsNorm n s f := by
  by_cases hfin : hsNorm n s f < ⊤
  swap
  · rw [not_lt, top_le_iff] at hfin
    rw [hfin, ENNReal.mul_top]
    · exact le_top
    · intro h0
      rw [eLpNorm_eq_zero_iff (continuous_wneg s).aestronglyMeasurable (by norm_num)] at h0
      have := h0.exists
      obtain ⟨ξ, hξ⟩ := (h0.and_frequently (Eventually.frequently (Eventually.of_forall
        (p := fun _ => True) (fun _ => trivial)))).exists
      simp only [wneg, Pi.zero_apply, Complex.ofReal_eq_zero] at hξ
      exact (Real.rpow_pos_of_pos (wt_pos n ξ) _).ne' hξ.1
  have hf : MemLp f 2 volume := by
    by_contra h
    rw [hsNorm_of_not_memLp n s f h] at hfin
    exact lt_irrefl _ hfin
  obtain ⟨hint, hle⟩ := integrable_FT_of_hsNorm hs f hf hfin
  rw [eLpNorm_congr_ae (ae_eq_fourierInv_of_hsNorm hs f hf hfin)]
  refine le_trans ?_ hle
  rw [eLpNorm_exponent_top]
  apply eLpNormEssSup_le_of_ae_enorm_bound
  refine Eventually.of_forall fun x => ?_
  rw [eLpNorm_one_eq_lintegral_enorm, Real.fourierInv_eq]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
  congr 1; ext ξ
  rw [← ofReal_norm, ← ofReal_norm, Circle.norm_smul]

end HunterPDE.Semilinear

end

/-! ## Part: Heat -/
section

open MeasureTheory SchwartzMap Filter Complex
open scoped ENNReal FourierTransform ContDiff Topology

namespace HunterPDE.Semilinear

variable {n : ℕ}

/-! ### Multiplication operators on L² -/

lemma memLp_mul_of_bdd (φ : EuclideanSpace ℝ (Fin n) → ℂ) (hφ : Continuous φ) (C : ℝ)
    (hC : ∀ ξ, ‖φ ξ‖ ≤ C) (F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    MemLp (fun ξ => φ ξ * F ξ) 2 volume :=
  (Lp.memLp F).of_le_mul (c := C)
    (hφ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable F))
    (Eventually.of_forall fun ξ => by rw [norm_mul]; gcongr; exact hC ξ)

/-- multiplication by a bounded continuous function, as a continuous linear operator on L² -/
noncomputable def mulL2 (φ : EuclideanSpace ℝ (Fin n) → ℂ) (hφ : Continuous φ) (C : ℝ)
    (hC : ∀ ξ, ‖φ ξ‖ ≤ C) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  LinearMap.mkContinuous
    { toFun := fun F => (memLp_mul_of_bdd φ hφ C hC F).toLp _
      map_add' := fun F G => by
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        filter_upwards [Lp.coeFn_add F G] with ξ h
        rw [h, Pi.add_apply, Pi.add_apply, mul_add]
      map_smul' := fun c F => by
        rw [← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        filter_upwards [Lp.coeFn_smul c F] with ξ h
        simp only [h, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
    (max C 0) (fun F => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp]
      have := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (p := 2) (μ := volume)
        (f := fun ξ => φ ξ * F ξ) (g := F) (c := max C 0)
        (Eventually.of_forall fun ξ => by
          rw [norm_mul]; gcongr; exact (hC ξ).trans (le_max_left _ _))
      rw [Lp.norm_def, ← ENNReal.toReal_ofReal (le_max_right C 0), ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (Lp.eLpNorm_ne_top F)) this)

lemma coeFn_mulL2 (φ : EuclideanSpace ℝ (Fin n) → ℂ) (hφ : Continuous φ) (C : ℝ)
    (hC : ∀ ξ, ‖φ ξ‖ ≤ C) (F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (mulL2 φ hφ C hC F : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] fun ξ => φ ξ * F ξ :=
  (memLp_mul_of_bdd φ hφ C hC F).coeFn_toLp

lemma norm_mulL2_le (φ : EuclideanSpace ℝ (Fin n) → ℂ) (hφ : Continuous φ) (C : ℝ)
    (hC : ∀ ξ, ‖φ ξ‖ ≤ C) (F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖mulL2 φ hφ C hC F‖ ≤ C * ‖F‖ := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ((mulL2 φ hφ C hC).le_opNorm F).trans ?_
  gcongr
  refine (LinearMap.mkContinuous_norm_le' _ _).trans ?_
  exact max_le (max_le le_rfl hC0) hC0

/-! ### The heat kernel -/

lemma heatKernel_nonneg {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ heatKernel n t x := by
  unfold heatKernel; positivity

lemma heatKernel_sub_comm (t : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    heatKernel n t (x - y) = heatKernel n t (y - x) := by
  unfold heatKernel; rw [norm_sub_rev]

lemma continuous_heatKernel (t : ℝ) : Continuous (heatKernel n t) := by
  unfold heatKernel; fun_prop

/-- the Gaussian Fourier multiplier `exp(-4π²t|ξ|²)` -/
noncomputable def gaussM (n : ℕ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((Real.exp (-(4 * Real.pi ^ 2 * t) * ‖ξ‖ ^ 2) : ℝ) : ℂ)

lemma continuous_gaussM (t : ℝ) : Continuous (gaussM n t) := by
  unfold gaussM; fun_prop

lemma norm_gaussM_le {t : ℝ} (ht : 0 ≤ t) (ξ : EuclideanSpace ℝ (Fin n)) : ‖gaussM n t ξ‖ ≤ 1 := by
  unfold gaussM
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  have : 0 ≤ 4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2 := by positivity
  nlinarith

/-- the Gaussian integral giving the heat kernel -/
lemma integral_gaussM_exp {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin n)) :
    ∫ ξ : EuclideanSpace ℝ (Fin n), cexp (-((4 * Real.pi ^ 2 * t : ℝ) : ℂ) * ‖ξ‖ ^ 2 +
      (2 * Real.pi * I) * (inner ℝ z ξ : ℂ)) = (heatKernel n t z : ℂ) := by
  have hb : 0 < (((4 * Real.pi ^ 2 * t : ℝ) : ℂ)).re := by
    simp only [ofReal_re]; positivity
  have := GaussianFourier.integral_cexp_neg_mul_sq_norm_add hb (2 * Real.pi * I) z
  rw [this]
  simp only [finrank_euclideanSpace, Fintype.card_fin, heatKernel]
  have hpos : 0 < 4 * Real.pi * t := by positivity
  have e1 : ((Real.pi : ℂ) / ((4 * Real.pi ^ 2 * t : ℝ) : ℂ)) ^ ((n : ℂ) / 2) =
      (((4 * Real.pi * t) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) := by
    have : (Real.pi : ℂ) / ((4 * Real.pi ^ 2 * t : ℝ) : ℂ) = (((4 * Real.pi * t)⁻¹ : ℝ) : ℂ) := by
      push_cast; field_simp
    rw [this, ← ofReal_natCast, ← ofReal_ofNat, ← ofReal_div, ← ofReal_cpow (by positivity),
      Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le, neg_div]
  have e2 : cexp ((2 * Real.pi * I) ^ 2 * ((‖z‖ : ℝ) : ℂ) ^ 2 /
      (4 * ((4 * Real.pi ^ 2 * t : ℝ) : ℂ))) = ((Real.exp (-‖z‖ ^ 2 / (4 * t)) : ℝ) : ℂ) := by
    rw [ofReal_exp]
    congr 1
    push_cast
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  rw [e1, e2, ofReal_mul]

lemma integrable_gauss_real {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) => Real.exp (-b * ‖x‖ ^ 2)) := by
  have hb' : 0 < ((b : ℂ)).re := by simpa using hb
  have := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb' 0
    (0 : EuclideanSpace ℝ (Fin n))).norm
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp only [zero_mul, add_zero, Complex.norm_exp]
  rw [show (-(b : ℂ) * ((‖x‖ : ℝ) : ℂ) ^ 2) = ((-b * ‖x‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_re]

lemma heatKernel_eq (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    heatKernel n t x = (4 * Real.pi * t) ^ (-(n : ℝ) / 2) * Real.exp (-(1 / (4 * t)) * ‖x‖ ^ 2) := by
  unfold heatKernel; congr 2; ring

lemma integrable_heatKernel {t : ℝ} (ht : 0 < t) : Integrable (heatKernel n t) := by
  rw [show heatKernel n t = _ from funext (heatKernel_eq t)]
  exact (integrable_gauss_real (by positivity)).const_mul _

lemma integral_heatKernel {t : ℝ} (ht : 0 < t) : ∫ x, heatKernel n t x = 1 := by
  simp_rw [heatKernel_eq]
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity)]
  rw [finrank_euclideanSpace, Fintype.card_fin]
  have hpos : 0 < 4 * Real.pi * t := by positivity
  have : Real.pi / (1 / (4 * t)) = 4 * Real.pi * t := by field_simp
  rw [this, neg_div, Real.rpow_neg hpos.le, inv_mul_cancel₀ (by positivity)]

lemma heatKernel_le {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    heatKernel n t x ≤ (4 * Real.pi * t) ^ (-(n : ℝ) / 2) := by
  rw [heatKernel_eq]
  have h1 : Real.exp (-(1 / (4 * t)) * ‖x‖ ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have : 0 ≤ 1 / (4 * t) * ‖x‖ ^ 2 := by positivity
    linarith
  calc _ ≤ (4 * Real.pi * t) ^ (-(n : ℝ) / 2) * 1 := by gcongr
    _ = _ := mul_one _

lemma memLp_heatKernel {t : ℝ} (ht : 0 < t) : MemLp (heatKernel n t) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (continuous_heatKernel t).aestronglyMeasurable]
  refine ((integrable_heatKernel ht).const_mul ((4 * Real.pi * t) ^ (-(n : ℝ) / 2))).mono'
    ((continuous_heatKernel t).norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have h0 := heatKernel_nonneg ht x
  rw [norm_pow, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg h0, sq]
  exact mul_le_mul_of_nonneg_right (heatKernel_le ht x) h0

/-- translates of the heat kernel are in L² -/
lemma memLp_heatKernel_sub {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    MemLp (fun y => (heatKernel n t (x - y) : ℂ)) 2 volume := by
  have h : MemLp (fun y => (heatKernel n t y : ℂ)) 2 volume := (memLp_heatKernel ht).ofReal
  exact h.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)

lemma integrable_heatKernel_mul {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n))
    (F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    Integrable (fun y => (heatKernel n t (x - y) : ℂ) * F y) volume :=
  (memLp_heatKernel_sub ht x).integrable_mul (Lp.memLp F)

lemma heatSemigroup_of_pos {t : ℝ} (ht : 0 < t) (h : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    heatSemigroup n t h x = ∫ y, (heatKernel n t (x - y) : ℂ) * h y := by
  simp [heatSemigroup, not_le.2 ht]

lemma heatSemigroup_real_of_pos {t : ℝ} (ht : 0 < t) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    heatSemigroup (𝕜 := ℝ) n t h x = ∫ y, heatKernel n t (x - y) * h y := by
  simp [heatSemigroup, not_le.2 ht]

lemma heatSemigroup_congr_ae {t : ℝ} (ht : 0 < t) {𝕜 : Type*} [RCLike 𝕜]
    {h₁ h₂ : EuclideanSpace ℝ (Fin n) → 𝕜} (h : h₁ =ᵐ[volume] h₂) :
    heatSemigroup n t h₁ = heatSemigroup n t h₂ := by
  ext x
  simp only [heatSemigroup, not_le.2 ht, if_false]
  apply integral_congr_ae
  filter_upwards [h] with y hy
  rw [hy]

/-- the heat semigroup commutes with the inclusion `ℝ → ℂ` -/
lemma heatSemigroup_ofReal (t : ℝ) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    heatSemigroup n t (fun y => (h y : ℂ)) x = (heatSemigroup (𝕜 := ℝ) n t h x : ℂ) := by
  by_cases ht : t ≤ 0
  · simp [heatSemigroup, ht]
  · simp only [heatSemigroup, ht, if_false]
    rw [← integral_complex_ofReal]
    congr 1; ext y; push_cast; rfl

end HunterPDE.Semilinear

end

/-! ## Part: HeatFT -/
section

open MeasureTheory SchwartzMap Filter Complex
open scoped ENNReal FourierTransform ContDiff Topology

namespace HunterPDE.Semilinear

variable {n : ℕ}

lemma integrable_gaussM {t : ℝ} (ht : 0 < t) : Integrable (gaussM n t) := by
  unfold gaussM
  exact (integrable_gauss_real (n := n) (by positivity)).ofReal

/-- the inverse Fourier transform of `m_t 𝓕ψ` is the heat semigroup applied to `ψ` -/
lemma fourierInv_gaussM_mul_fourier {t : ℝ} (ht : 0 < t) (ψ : EuclideanSpace ℝ (Fin n) → ℂ)
    (hψ : Integrable ψ) (y : EuclideanSpace ℝ (Fin n)) :
    𝓕⁻ (fun ξ => gaussM n t ξ * 𝓕 ψ ξ) y = ∫ x, (heatKernel n t (y - x) : ℂ) * ψ x := by
  set φ : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ => gaussM n t ξ * (𝐞 (inner ℝ ξ y) : ℂ)
  have hφ : Integrable φ := by
    refine (integrable_gaussM ht).mul_bdd (c := 1) ?_ (Eventually.of_forall fun ξ => le_of_eq (Circle.norm_coe _))
    exact (Continuous.aestronglyMeasurable (by fun_prop))
  have h1 : 𝓕⁻ (fun ξ => gaussM n t ξ * 𝓕 ψ ξ) y = ∫ ξ, 𝓕 ψ ξ • φ ξ := by
    rw [Real.fourierInv_eq]
    congr 1; ext ξ
    simp only [φ, Circle.smul_def, smul_eq_mul]
    ring
  rw [h1, integral_fourier_smul_eq_of_integrable ψ φ hψ hφ]
  congr 1; ext x
  rw [smul_eq_mul, mul_comm]
  congr 1
  rw [Real.fourier_eq, ← integral_gaussM_exp ht (y - x)]
  congr 1; ext ξ
  simp only [φ, gaussM, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, ofReal_exp]
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [inner_sub_left, real_inner_comm ξ y, real_inner_comm ξ x]
  push_cast
  ring

lemma integral_norm_heat_mul_le {t : ℝ} (ht : 0 < t)
    (F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (x : EuclideanSpace ℝ (Fin n)) :
    ∫ y, ‖(heatKernel n t (x - y) : ℂ)‖ * ‖F y‖ ≤
      ((∫ y, heatKernel n t y ^ 2) + ∫ y, ‖F y‖ ^ 2) / 2 := by
  have hK2 : Integrable (fun y => heatKernel n t (x - y) ^ 2) := by
    have := (memLp_two_iff_integrable_sq_norm (continuous_heatKernel (n := n) t).aestronglyMeasurable).1
      (memLp_heatKernel ht)
    simp only [Real.norm_eq_abs, sq_abs] at this
    exact this.comp_sub_left x
  have hF2 : Integrable (fun y => ‖F y‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).1 (Lp.memLp F)
  calc ∫ y, ‖(heatKernel n t (x - y) : ℂ)‖ * ‖F y‖
      ≤ ∫ y, (heatKernel n t (x - y) ^ 2 + ‖F y‖ ^ 2) / 2 := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun y => by positivity)
        · exact (hK2.add hF2).div_const 2
        · refine Eventually.of_forall fun y => ?_
          simp only [Complex.norm_real, Real.norm_eq_abs]
          nlinarith [sq_nonneg (|heatKernel n t (x - y)| - ‖F y‖), sq_abs (heatKernel n t (x - y))]
    _ = ((∫ y, heatKernel n t y ^ 2) + ∫ y, ‖F y‖ ^ 2) / 2 := by
        rw [integral_div, integral_add hK2 hF2,
          integral_sub_left_eq_self (fun y => heatKernel n t y ^ 2) volume x]

/-- L² estimate of the heat convolution, pointwise -/
lemma norm_heat_L2_le {t : ℝ} (ht : 0 < t)
    (F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (x : EuclideanSpace ℝ (Fin n)) :
    ‖heatSemigroup n t (F : EuclideanSpace ℝ (Fin n) → ℂ) x‖ ≤
      ((∫ y, heatKernel n t y ^ 2) + ∫ y, ‖F y‖ ^ 2) / 2 := by
  rw [heatSemigroup_of_pos ht]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp_rw [norm_mul]
  exact integral_norm_heat_mul_le ht F x

lemma aestronglyMeasurable_heat {t : ℝ} (ht : 0 < t)
    (F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    AEStronglyMeasurable (heatSemigroup n t (F : EuclideanSpace ℝ (Fin n) → ℂ)) volume := by
  rw [show heatSemigroup n t (F : EuclideanSpace ℝ (Fin n) → ℂ) =
    fun x => ∫ y, (heatKernel n t (x - y) : ℂ) * F y from funext (heatSemigroup_of_pos ht _)]
  apply AEStronglyMeasurable.integral_prod_right' (f := fun p :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => (heatKernel n t (p.1 - p.2) : ℂ) * F p.2)
  apply AEStronglyMeasurable.mul
  · exact (Continuous.aestronglyMeasurable (by
      have := continuous_heatKernel (n := n) t; fun_prop))
  · exact (Lp.aestronglyMeasurable F).comp_snd

lemma memLp_top_heat {t : ℝ} (ht : 0 < t)
    (F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    MemLp (heatSemigroup n t (F : EuclideanSpace ℝ (Fin n) → ℂ)) ⊤ volume :=
  memLp_top_of_bound (aestronglyMeasurable_heat ht F) _
    (Eventually.of_forall fun x => norm_heat_L2_le ht F x)

lemma inner_FT_symm (a b : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    inner ℂ a ((FT n).symm b) = inner ℂ (FT n a) b := by
  conv_lhs => rw [← (FT n).inner_map_map a ((FT n).symm b)]
  simp

lemma inner_FT_symm' (a b : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    inner ℂ ((FT n).symm a) b = inner ℂ a (FT n b) := by
  conv_lhs => rw [← (FT n).inner_map_map ((FT n).symm a) b]
  simp

lemma inner_mulL2_gaussM {t : ℝ} (ht : 0 ≤ t)
    (a b : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    inner ℂ a (mulL2 (gaussM n t) (continuous_gaussM t) 1 (norm_gaussM_le ht) b) =
      inner ℂ (mulL2 (gaussM n t) (continuous_gaussM t) 1 (norm_gaussM_le ht) a) b := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_mulL2 (gaussM n t) (continuous_gaussM t) 1 (norm_gaussM_le ht) a,
    coeFn_mulL2 (gaussM n t) (continuous_gaussM t) 1 (norm_gaussM_le ht) b] with x ha hb
  rw [ha, hb]
  simp only [RCLike.inner_apply, map_mul, gaussM, Complex.conj_ofReal]
  ring

/-- the test-function side computation for the heat multiplier identity -/
lemma heat_FT_testfn {t : ℝ} (ht : 0 < t) (ψ : EuclideanSpace ℝ (Fin n) → ℂ)
    (hψ1 : Integrable ψ) (hψ2 : MemLp ψ 2 volume) :
    ((FT n).symm (mulL2 (gaussM n t) (continuous_gaussM t) 1 (norm_gaussM_le ht.le)
      (FT n (hψ2.toLp ψ))) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun y => ∫ x, (heatKernel n t (y - x) : ℂ) * ψ x := by
  set φ₀ : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ => gaussM n t ξ * 𝓕 ψ ξ
  have hae : (mulL2 (gaussM n t) (continuous_gaussM t) 1 (norm_gaussM_le ht.le)
      (FT n (hψ2.toLp ψ)) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] φ₀ := by
    filter_upwards [coeFn_mulL2 (gaussM n t) (continuous_gaussM t) 1 (norm_gaussM_le ht.le)
      (FT n (hψ2.toLp ψ)), FT_toLp_ae ψ hψ1 hψ2] with ξ h1 h2
    rw [h1, h2]
  have h02 : MemLp φ₀ 2 volume := (Lp.memLp _).ae_eq hae
  have h01 : Integrable φ₀ := by
    refine (integrable_gaussM ht).mul_bdd (c := ∫ v, ‖ψ v‖)
      (continuous_fourier_of_integrable hψ1).aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  have heq : mulL2 (gaussM n t) (continuous_gaussM t) 1 (norm_gaussM_le ht.le)
      (FT n (hψ2.toLp ψ)) = h02.toLp φ₀ := by
    rw [← Lp.toLp_coeFn (mulL2 (gaussM n t) (continuous_gaussM t) 1 (norm_gaussM_le ht.le)
      (FT n (hψ2.toLp ψ))) (Lp.memLp _)]
    exact MemLp.toLp_congr _ _ hae
  rw [heq]
  refine (FT_symm_toLp_ae φ₀ h01 h02).trans (Eventually.of_forall fun y => ?_)
  exact fourierInv_gaussM_mul_fourier ht ψ hψ1 y

/-- Fubini for the heat convolution tested against an integrable function -/
lemma integral_mul_heat_swap {t : ℝ} (ht : 0 < t) (ψ : EuclideanSpace ℝ (Fin n) → ℂ)
    (hψc : Continuous ψ) (hψ1 : Integrable ψ)
    (F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ∫ x, ψ x * ∫ y, (heatKernel n t (x - y) : ℂ) * F y =
      ∫ y, (∫ x, (heatKernel n t (y - x) : ℂ) * ψ x) * F y := by
  set f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℂ :=
    fun x y => ψ x * ((heatKernel n t (x - y) : ℂ) * F y)
  have hfm : AEStronglyMeasurable (Function.uncurry f) (volume.prod volume) := by
    apply AEStronglyMeasurable.mul
    · exact (hψc.comp continuous_fst).aestronglyMeasurable
    apply AEStronglyMeasurable.mul
    · exact (Continuous.aestronglyMeasurable (by
        have := continuous_heatKernel (n := n) t; fun_prop))
    · exact (Lp.aestronglyMeasurable F).comp_snd
  have hfi : Integrable (Function.uncurry f) (volume.prod volume) := by
    rw [integrable_prod_iff hfm]
    constructor
    · exact Eventually.of_forall fun x => by
        simpa [f] using (integrable_heatKernel_mul ht x F).const_mul (ψ x)
    · refine (hψ1.norm.mul_const (((∫ y, heatKernel n t y ^ 2) + ∫ y, ‖F y‖ ^ 2) / 2)).mono'
        hfm.norm.integral_prod_right' (Eventually.of_forall fun x => ?_)
      simp only [Function.uncurry_apply_pair, f, norm_mul]
      rw [integral_const_mul, Real.norm_of_nonneg (by positivity)]
      gcongr
      exact integral_norm_heat_mul_le ht F x
  calc ∫ x, ψ x * ∫ y, (heatKernel n t (x - y) : ℂ) * F y
      = ∫ x, ∫ y, f x y := by
        congr 1; ext x; rw [← integral_const_mul]
    _ = ∫ y, ∫ x, f x y := integral_integral_swap hfi
    _ = ∫ y, (∫ x, (heatKernel n t (y - x) : ℂ) * ψ x) * F y := by
        congr 1; ext y
        simp only [f]
        rw [← integral_mul_const]
        congr 1; ext x
        rw [heatKernel_sub_comm]; ring

/-- **Heat multiplier identity**: for `t > 0` and `F ∈ L²`,
`𝓕⁻¹(e^{-4π²t|ξ|²} 𝓕F) = e^{tΔ}F` almost everywhere. -/
theorem heat_FT {t : ℝ} (ht : 0 < t) (F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ((FT n).symm (mulL2 (gaussM n t) (continuous_gaussM t) 1 (norm_gaussM_le ht.le) (FT n F)) :
      EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] heatSemigroup n t (F : EuclideanSpace ℝ (Fin n) → ℂ) := by
  have h1 := (memLp_top_heat ht F).locallyIntegrable le_top
  have h2 := (Lp.memLp ((FT n).symm (mulL2 (gaussM n t) (continuous_gaussM t) 1
    (norm_gaussM_le ht.le) (FT n F)))).locallyIntegrable (by norm_num)
  refine ae_eq_of_integral_contDiff_smul_eq h2 h1 ?_
  intro g hg hgc
  have hψc : Continuous (fun x => (g x : ℂ)) := Complex.continuous_ofReal.comp hg.continuous
  have hψs : HasCompactSupport (fun x => (g x : ℂ)) := hgc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hψ2 : MemLp (fun x => (g x : ℂ)) 2 volume := hψc.memLp_of_hasCompactSupport hψs
  have hψ1 : Integrable (fun x => (g x : ℂ)) := hψc.integrable_of_hasCompactSupport hψs
  have hQ := heat_FT_testfn ht _ hψ1 hψ2
  have hQr : ∀ y, (starRingEnd ℂ) (∫ x, (heatKernel n t (y - x) : ℂ) * (g x : ℂ)) =
      ∫ x, (heatKernel n t (y - x) : ℂ) * (g x : ℂ) := by
    intro y
    rw [← integral_conj]
    congr 1; ext x
    simp [map_mul, Complex.conj_ofReal]
  have e1 : ∫ x, g x • ((FT n).symm (mulL2 (gaussM n t) (continuous_gaussM t) 1
      (norm_gaussM_le ht.le) (FT n F)) : EuclideanSpace ℝ (Fin n) → ℂ) x =
      inner ℂ (hψ2.toLp _) ((FT n).symm (mulL2 (gaussM n t) (continuous_gaussM t) 1
        (norm_gaussM_le ht.le) (FT n F))) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hψ2.coeFn_toLp] with x hx
    rw [hx]
    simp [RCLike.inner_apply, Complex.real_smul, mul_comm]
  rw [e1, inner_FT_symm, inner_mulL2_gaussM ht.le, ← inner_FT_symm', L2.inner_def]
  simp_rw [heatSemigroup_of_pos ht, Complex.real_smul]
  rw [integral_mul_heat_swap ht _ hψc hψ1 F]
  apply integral_congr_ae
  filter_upwards [hQ] with y hy
  rw [RCLike.inner_apply, hy, hQr, mul_comm]

end HunterPDE.Semilinear

end

/-! ## Part: Ops -/
section

open MeasureTheory Filter Complex
open scoped ENNReal FourierTransform ContDiff Topology

namespace HunterPDE.Semilinear

variable {n : ℕ}

/-- lintegral form of finiteness of the L² norm -/
lemma lintegral_enorm_sq_lt_top (v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ∫⁻ ξ, ‖v ξ‖ₑ ^ 2 < ⊤ := by
  have h := Lp.eLpNorm_lt_top v
  rw [eLpNorm_two_eq] at h
  by_contra hc
  rw [not_lt, top_le_iff] at hc
  rw [hc, ENNReal.top_rpow_of_pos (by norm_num)] at h
  exact lt_irrefl _ h

/-- dominated convergence for multiplication operators on L² -/
lemma tendsto_mulL2 {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (φ : ι → EuclideanSpace ℝ (Fin n) → ℂ) (φ0 : EuclideanSpace ℝ (Fin n) → ℂ)
    (hφ : ∀ i, Continuous (φ i)) (hφ0 : Continuous φ0) (Ci : ι → ℝ) (hCi : ∀ i ξ, ‖φ i ξ‖ ≤ Ci i)
    (C0 : ℝ) (hC0 : ∀ ξ, ‖φ0 ξ‖ ≤ C0) (C : ℝ) (hC : ∀ᶠ i in l, ∀ ξ, ‖φ i ξ‖ ≤ C)
    (hlim : ∀ ξ, Tendsto (fun i => φ i ξ) l (𝓝 (φ0 ξ)))
    (v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    Tendsto (fun i => mulL2 (φ i) (hφ i) (Ci i) (hCi i) v) l (𝓝 (mulL2 φ0 hφ0 C0 hC0 v)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have key : ∀ i, ‖mulL2 (φ i) (hφ i) (Ci i) (hCi i) v - mulL2 φ0 hφ0 C0 hC0 v‖ =
      (eLpNorm (fun ξ => (φ i ξ - φ0 ξ) * v ξ) 2 volume).toReal := by
    intro i
    rw [Lp.norm_def]
    congr 1
    apply eLpNorm_congr_ae
    filter_upwards [Lp.coeFn_sub (mulL2 (φ i) (hφ i) (Ci i) (hCi i) v) (mulL2 φ0 hφ0 C0 hC0 v),
      coeFn_mulL2 (φ i) (hφ i) (Ci i) (hCi i) v, coeFn_mulL2 φ0 hφ0 C0 hC0 v] with ξ h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]; ring
  simp_rw [key]
  have hvm : Measurable (v : EuclideanSpace ℝ (Fin n) → ℂ) := (Lp.stronglyMeasurable v).measurable
  have hint : Tendsto (fun i => ∫⁻ ξ, ‖(φ i ξ - φ0 ξ) * v ξ‖ₑ ^ 2) l (𝓝 0) := by
    have := tendsto_lintegral_filter_of_dominated_convergence (μ := volume) (l := l)
      (F := fun i ξ => ‖(φ i ξ - φ0 ξ) * v ξ‖ₑ ^ 2) (f := fun _ => 0)
      (fun ξ => ENNReal.ofReal ((C + C0) ^ 2) * ‖v ξ‖ₑ ^ 2)
      (Eventually.of_forall fun i => (((hφ i).measurable.sub hφ0.measurable).mul hvm).enorm.pow_const 2)
      (hC.mono fun i hi => Eventually.of_forall fun ξ => by
        rw [enorm_mul, mul_pow]
        gcongr
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        have h1 : ‖φ i ξ - φ0 ξ‖ ≤ C + C0 := by
          calc _ ≤ ‖φ i ξ‖ + ‖φ0 ξ‖ := norm_sub_le _ _
            _ ≤ C + C0 := by linarith [hi ξ, hC0 ξ]
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2)
      (by rw [lintegral_const_mul _ (hvm.enorm.pow_const 2)]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lintegral_enorm_sq_lt_top v).ne)
      (Eventually.of_forall fun ξ => by
        have h1 : Tendsto (fun i => (φ i ξ - φ0 ξ) * v ξ) l (𝓝 ((φ0 ξ - φ0 ξ) * v ξ)) :=
          ((hlim ξ).sub tendsto_const_nhds).mul tendsto_const_nhds
        rw [sub_self, zero_mul] at h1
        have h2 := (ENNReal.continuous_pow 2).continuousAt.tendsto.comp
          (continuous_enorm.continuousAt.tendsto.comp h1)
        rw [enorm_zero, zero_pow two_ne_zero] at h2
        exact h2)
    simpa using this
  have h2 : Tendsto (fun i => eLpNorm (fun ξ => (φ i ξ - φ0 ξ) * v ξ) 2 volume) l (𝓝 0) := by
    simp_rw [eLpNorm_two_eq]
    have := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).continuousAt.tendsto.comp hint
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at this
    exact this
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
  rw [ENNReal.toReal_zero] at this
  exact this

/-! ### Weights and the operators of the fixed-point argument -/

/-- `w^β` as a complex function -/
noncomputable def wpow (n : ℕ) (β : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((wt n ξ ^ β : ℝ) : ℂ)

lemma continuous_wpow (β : ℝ) : Continuous (wpow n β) := by
  unfold wpow
  exact Complex.continuous_ofReal.comp ((continuous_wt n).rpow_const
      (fun ξ => Or.inl (wt_pos n ξ).ne'))

lemma norm_wpow_le_one {β : ℝ} (hβ : β ≤ 0) (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖wpow n β ξ‖ ≤ 1 := by
  unfold wpow
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (wt_pos n ξ).le _)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_wt n ξ) hβ

lemma wpow_mul_wpow (β γ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    wpow n β ξ * wpow n γ ξ = wpow n (β + γ) ξ := by
  unfold wpow
  rw [← Complex.ofReal_mul, ← Real.rpow_add (wt_pos n ξ)]

lemma wpow_zero (ξ : EuclideanSpace ℝ (Fin n)) : wpow n 0 ξ = 1 := by
  simp [wpow]

/-- the smoothing multiplier `w^α e^{-4π²τ|ξ|²}` -/
noncomputable def sigma (n : ℕ) (α τ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  wpow n α ξ * gaussM n τ ξ

lemma continuous_sigma (α τ : ℝ) : Continuous (sigma n α τ) :=
  (continuous_wpow α).mul (continuous_gaussM τ)

lemma rpow_le_exp_self {α y : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hy : 0 ≤ y) :
    y ^ α ≤ Real.exp y := by
  rcases le_or_gt y 1 with h | h
  · exact (Real.rpow_le_one hy h hα0).trans (Real.one_le_exp hy)
  · calc y ^ α ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h.le hα1
      _ = y := Real.rpow_one y
      _ ≤ y + 1 := by linarith
      _ ≤ Real.exp y := Real.add_one_le_exp y

/-- **smoothing bound** for the heat multiplier (Lemma 5.50, constant `1` for `α ≤ 1`) -/
lemma norm_sigma_le {α τ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hτ : 0 < τ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ‖sigma n α τ ξ‖ ≤ Real.exp τ * τ ^ (-α) := by
  unfold sigma wpow gaussM
  have hw := wt_pos n ξ
  rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have e1 : -(4 * Real.pi ^ 2 * τ) * ‖ξ‖ ^ 2 = τ - τ * wt n ξ := by unfold wt; ring
  rw [e1, Real.exp_sub]
  have hy := rpow_le_exp_self hα0 hα1 (by positivity : 0 ≤ τ * wt n ξ)
  rw [Real.mul_rpow hτ.le hw.le] at hy
  have hτa : 0 < τ ^ α := Real.rpow_pos_of_pos hτ α
  have hE : 0 < Real.exp (τ * wt n ξ) := Real.exp_pos _
  rw [Real.rpow_neg hτ.le]
  rw [div_eq_mul_inv, ← mul_assoc, mul_comm (wt n ξ ^ α), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos τ).le
  rw [← div_eq_mul_inv, div_le_iff₀ hE, inv_mul_eq_div, le_div_iff₀ hτa]
  linarith

/-- the smoothing operator `S_τ = w^α e^{-τA}` on the Fourier side (`0 < τ`, `0 ≤ α ≤ 1`) -/
noncomputable def Sop (n : ℕ) (α τ : ℝ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  if h : 0 < τ ∧ 0 ≤ α ∧ α ≤ 1 then
    mulL2 (sigma n α τ) (continuous_sigma α τ) (Real.exp τ * τ ^ (-α))
      (norm_sigma_le h.2.1 h.2.2 h.1)
  else 0

/-- the heat semigroup on the Fourier side (`τ ≥ 0`) -/
noncomputable def Eop (n : ℕ) (τ : ℝ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  if h : 0 ≤ τ then mulL2 (gaussM n τ) (continuous_gaussM τ) 1 (norm_gaussM_le h) else 0

/-- recovery of the physical function from the weighted Fourier transform:
`P W = 𝓕⁻¹(w^{-α} W)` -/
noncomputable def Pop (n : ℕ) (α : ℝ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  if h : 0 ≤ α then
    (FT n).symm.toLinearIsometry.toContinuousLinearMap ∘L
      mulL2 (wpow n (-α)) (continuous_wpow (-α)) 1 (norm_wpow_le_one (by linarith))
  else 0

lemma Sop_of_pos {α τ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hτ : 0 < τ) :
    Sop n α τ = mulL2 (sigma n α τ) (continuous_sigma α τ) (Real.exp τ * τ ^ (-α))
      (norm_sigma_le hα0 hα1 hτ) := by
  simp [Sop, hτ, hα0, hα1]

lemma Sop_of_nonpos {α τ : ℝ} (hτ : τ ≤ 0) : Sop n α τ = 0 := by
  simp [Sop, not_lt.2 hτ]

lemma Eop_of_nonneg {τ : ℝ} (hτ : 0 ≤ τ) :
    Eop n τ = mulL2 (gaussM n τ) (continuous_gaussM τ) 1 (norm_gaussM_le hτ) := by
  simp [Eop, hτ]

lemma Pop_apply {α : ℝ} (hα : 0 ≤ α) (W : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    Pop n α W = (FT n).symm
      (mulL2 (wpow n (-α)) (continuous_wpow (-α)) 1 (norm_wpow_le_one (by linarith)) W) := by
  simp [Pop, hα]

lemma norm_Sop_le {α τ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hτ : 0 < τ)
    (v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖Sop n α τ v‖ ≤ Real.exp τ * τ ^ (-α) * ‖v‖ := by
  rw [Sop_of_pos hα0 hα1 hτ]; exact norm_mulL2_le _ _ _ _ v

lemma norm_Eop_le {τ : ℝ} (hτ : 0 ≤ τ)
    (v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) : ‖Eop n τ v‖ ≤ ‖v‖ := by
  rw [Eop_of_nonneg hτ]
  have := norm_mulL2_le _ (continuous_gaussM τ) 1 (norm_gaussM_le (n := n) hτ) v
  linarith

lemma norm_Pop_le {α : ℝ} (hα : 0 ≤ α)
    (v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) : ‖Pop n α v‖ ≤ ‖v‖ := by
  rw [Pop_apply hα, LinearIsometryEquiv.norm_map]
  have := norm_mulL2_le _ (continuous_wpow (n := n) (-α)) 1 (norm_wpow_le_one (by linarith)) v
  linarith

lemma FT_Pop {α : ℝ} (hα : 0 ≤ α) (W : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (FT n (Pop n α W) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] fun ξ => wpow n (-α) ξ * W ξ := by
  rw [Pop_apply hα, LinearIsometryEquiv.apply_symm_apply]
  exact coeFn_mulL2 _ _ _ _ W

/-- `P ∘ S_τ = 𝓕⁻¹ ∘ e^{-τA}` -/
lemma Pop_Sop {α τ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hτ : 0 < τ)
    (v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    Pop n α (Sop n α τ v) =
      (FT n).symm (mulL2 (gaussM n τ) (continuous_gaussM τ) 1 (norm_gaussM_le hτ.le) v) := by
  rw [Pop_apply hα0, Sop_of_pos hα0 hα1 hτ]
  congr 1
  apply Lp.ext
  filter_upwards [coeFn_mulL2 (gaussM n τ) (continuous_gaussM τ) 1 (norm_gaussM_le hτ.le) v,
    coeFn_mulL2 (wpow n (-α)) (continuous_wpow (-α)) 1 (norm_wpow_le_one (by linarith))
      (mulL2 (sigma n α τ) (continuous_sigma α τ) (Real.exp τ * τ ^ (-α))
        (norm_sigma_le hα0 hα1 hτ) v),
    coeFn_mulL2 (sigma n α τ) (continuous_sigma α τ) (Real.exp τ * τ ^ (-α))
        (norm_sigma_le hα0 hα1 hτ) v] with ξ h1 h2 h3
  rw [h1, h2, h3]
  simp only [sigma]
  rw [← mul_assoc, ← mul_assoc, wpow_mul_wpow, neg_add_cancel, wpow_zero, one_mul]

/-- `P ∘ E_τ = 𝓕⁻¹ ∘ e^{-τA} ∘ w^{-α}` -/
lemma Pop_Eop {α τ : ℝ} (hα0 : 0 ≤ α) (hτ : 0 ≤ τ)
    (v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    Pop n α (Eop n τ v) = (FT n).symm (mulL2 (gaussM n τ) (continuous_gaussM τ) 1
      (norm_gaussM_le hτ) (mulL2 (wpow n (-α)) (continuous_wpow (-α)) 1
        (norm_wpow_le_one (by linarith)) v)) := by
  rw [Pop_apply hα0, Eop_of_nonneg hτ]
  congr 1
  apply Lp.ext
  filter_upwards [coeFn_mulL2 (gaussM n τ) (continuous_gaussM τ) 1 (norm_gaussM_le hτ)
      (mulL2 (wpow n (-α)) (continuous_wpow (-α)) 1 (norm_wpow_le_one (by linarith)) v),
    coeFn_mulL2 (wpow n (-α)) (continuous_wpow (-α)) 1 (norm_wpow_le_one (by linarith))
      (mulL2 (gaussM n τ) (continuous_gaussM τ) 1 (norm_gaussM_le hτ) v),
    coeFn_mulL2 (wpow n (-α)) (continuous_wpow (-α)) 1 (norm_wpow_le_one (by linarith)) v,
    coeFn_mulL2 (gaussM n τ) (continuous_gaussM τ) 1 (norm_gaussM_le hτ) v] with ξ h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  ring

/-- the `H^{2α}` norm of `P W` is the `L²` norm of `W` -/
lemma hsNorm_Pop {α : ℝ} (hα : 0 ≤ α) (W : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    hsNorm n (2 * α) (Pop n α W : EuclideanSpace ℝ (Fin n) → ℂ) = eLpNorm W 2 volume := by
  rw [hsNorm_eq_eLpNorm n (2 * α) _ (Lp.memLp _), Lp.toLp_coeFn]
  apply eLpNorm_congr_ae
  filter_upwards [FT_Pop hα W] with ξ h
  simp only [wF, h]
  rw [← mul_assoc]
  have : ((wt n ξ ^ (2 * α / 2) : ℝ) : ℂ) = wpow n α ξ := by
    unfold wpow; congr 2; ring
  rw [this, wpow_mul_wpow, add_neg_cancel, wpow_zero, one_mul]

/-- the Sobolev embedding on the Fourier side -/
lemma eLpNorm_top_Pop_le {α : ℝ} (hα : (n : ℝ) / 4 < α)
    (W : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    eLpNorm (Pop n α W : EuclideanSpace ℝ (Fin n) → ℂ) ⊤ volume ≤
      eLpNorm (wneg n (2 * α)) 2 volume * eLpNorm W 2 volume := by
  have hα0 : 0 ≤ α := le_trans (by positivity) hα.le
  rw [← hsNorm_Pop hα0 W]
  exact eLpNorm_top_le_hsNorm (by linarith) _

end HunterPDE.Semilinear

end

/-! ## Part: Smoothing -/
section

open MeasureTheory Filter Set
open scoped ENNReal FourierTransform Nat

namespace HunterPDE.Semilinear

variable {n : ℕ}

lemma rpow_le_C_exp {α y : ℝ} (hα : 0 ≤ α) (hy : 0 ≤ y) :
    y ^ α ≤ (1 + (⌈α⌉₊ ! : ℝ)) * Real.exp y := by
  have hk : 0 < (⌈α⌉₊ ! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have he : 1 ≤ Real.exp y := Real.one_le_exp hy
  rcases le_or_gt y 1 with h | h
  · calc y ^ α ≤ 1 := Real.rpow_le_one hy h hα
      _ ≤ (1 + (⌈α⌉₊ ! : ℝ)) * Real.exp y := by nlinarith
  · have h1 : y ^ α ≤ y ^ (⌈α⌉₊ : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h.le (Nat.le_ceil α)
    rw [Real.rpow_natCast] at h1
    have h2 : y ^ ⌈α⌉₊ / ⌈α⌉₊ ! ≤ Real.exp y := Real.pow_div_factorial_le_exp y hy _
    rw [div_le_iff₀ hk] at h2
    nlinarith

lemma norm_sigma_le_general {α τ : ℝ} (hα : 0 ≤ α) (hτ : 0 < τ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖sigma n α τ ξ‖ ≤ (1 + (⌈α⌉₊ ! : ℝ)) * Real.exp τ * τ ^ (-α) := by
  unfold sigma wpow gaussM
  have hw := wt_pos n ξ
  rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have e1 : -(4 * Real.pi ^ 2 * τ) * ‖ξ‖ ^ 2 = τ - τ * wt n ξ := by unfold wt; ring
  rw [e1, Real.exp_sub]
  have hy := rpow_le_C_exp hα (by positivity : 0 ≤ τ * wt n ξ)
  rw [Real.mul_rpow hτ.le hw.le] at hy
  have hτa : 0 < τ ^ α := Real.rpow_pos_of_pos hτ α
  have hE : 0 < Real.exp (τ * wt n ξ) := Real.exp_pos _
  rw [Real.rpow_neg hτ.le]
  rw [div_eq_mul_inv]
  have key : wt n ξ ^ α * (Real.exp (τ * wt n ξ))⁻¹ ≤ (1 + (⌈α⌉₊ ! : ℝ)) * (τ ^ α)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ hE, mul_assoc, mul_comm ((τ ^ α)⁻¹), ← mul_assoc,
      ← div_eq_mul_inv, le_div_iff₀ hτa]
    linarith
  calc wt n ξ ^ α * (Real.exp τ * (Real.exp (τ * wt n ξ))⁻¹)
      = Real.exp τ * (wt n ξ ^ α * (Real.exp (τ * wt n ξ))⁻¹) := by ring
    _ ≤ Real.exp τ * ((1 + (⌈α⌉₊ ! : ℝ)) * (τ ^ α)⁻¹) :=
        mul_le_mul_of_nonneg_left key (Real.exp_pos τ).le
    _ = _ := by ring

/-- **Lemma 5.50** (smoothing of the heat semigroup from `L²` into `H^{2α}`) -/
theorem heat_smoothing' (n : ℕ) (α : ℝ) (hα : 0 < α) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → ∀ h : EuclideanSpace ℝ (Fin n) → ℂ, MemLp h 2 volume →
      hsNorm n (2 * α) (heatSemigroup n t h) < ⊤ ∧
      hsNorm n (2 * α) (heatSemigroup n t h) ≤
        ENNReal.ofReal (C * Real.exp t / t ^ α) * eLpNorm h 2 volume := by
  refine ⟨1 + (⌈α⌉₊ ! : ℝ), fun t ht h hh => ?_⟩
  set H := hh.toLp h
  set X := mulL2 (gaussM n t) (continuous_gaussM t) 1 (norm_gaussM_le ht.le) (FT n H)
  have heq : heatSemigroup n t h = heatSemigroup n t (H : EuclideanSpace ℝ (Fin n) → ℂ) :=
    heatSemigroup_congr_ae ht hh.coeFn_toLp.symm
  have hb : hsNorm n (2 * α) (heatSemigroup n t h) ≤
      ENNReal.ofReal ((1 + (⌈α⌉₊ ! : ℝ)) * Real.exp t * t ^ (-α)) * eLpNorm h 2 volume := by
    rw [heq, ← hsNorm_congr_ae n _ (heat_FT ht H), hsNorm_eq_eLpNorm n _ _ (Lp.memLp _),
      Lp.toLp_coeFn]
    have hX : wF n (2 * α) ((FT n).symm X) =ᵐ[volume]
        fun ξ => sigma n α t ξ * FT n H ξ := by
      filter_upwards [coeFn_mulL2 (gaussM n t) (continuous_gaussM t) 1 (norm_gaussM_le ht.le)
        (FT n H)] with ξ h1
      simp only [wF, LinearIsometryEquiv.apply_symm_apply, X, h1, sigma, wpow]
      rw [show 2 * α / 2 = α by ring]
      ring
    rw [eLpNorm_congr_ae hX]
    have := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (p := 2) (μ := volume)
      (f := fun ξ => sigma n α t ξ * FT n H ξ) (g := FT n H)
      (c := (1 + (⌈α⌉₊ ! : ℝ)) * Real.exp t * t ^ (-α))
      (Eventually.of_forall fun ξ => by
        rw [norm_mul]; gcongr; exact norm_sigma_le_general hα.le ht ξ)
    refine this.trans (le_of_eq ?_)
    rw [eLpNorm_FT]
    congr 1
    exact eLpNorm_congr_ae hh.coeFn_toLp
  have e : (1 + (⌈α⌉₊ ! : ℝ)) * Real.exp t / t ^ α =
      (1 + (⌈α⌉₊ ! : ℝ)) * Real.exp t * t ^ (-α) := by
    rw [Real.rpow_neg ht.le, div_eq_mul_inv]
  rw [e]
  exact ⟨hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh.2), hb⟩

end HunterPDE.Semilinear

end

open MeasureTheory
open scoped ENNReal
open HunterPDE.Semilinear

theorem solution (n : ℕ) (α : ℝ) (hα : 0 < α) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → ∀ h : EuclideanSpace ℝ (Fin n) → ℂ, MemLp h 2 volume →
      hsNorm n (2 * α) (heatSemigroup n t h) < ⊤ ∧
      hsNorm n (2 * α) (heatSemigroup n t h) ≤
        ENNReal.ofReal (C * Real.exp t / t ^ α) * eLpNorm h 2 volume :=
  heat_smoothing' n α hα
