-- Prove2me | solution 1 for IncoherentPurity.Adaptive.gaussian_testing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:29:27.955799+00:00
-- url     : https://prove2.me/submissions/18c1891e-5c22-497d-b65f-b95cdbd65a1f

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Theorems.hex_84.hex_49.Thm_IncoherentPurity_Adaptive_fisher_bound
import Theorems.hex_e5.hex_b3.Thm_IncoherentPurity_Adaptive_fisher_tv

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive

lemma aux_gt_pdf_eq (m y : ℝ) :
    gaussianPDFReal m 1 y = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y - m) ^ 2 / 2) := by
  simp [gaussianPDFReal]

lemma aux_gt_c_le : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
  apply inv_le_one_of_one_le₀
  rw [Real.one_le_sqrt]
  nlinarith [Real.pi_gt_three]

lemma aux_gt_pdf_le_one (m y : ℝ) : gaussianPDFReal m 1 y ≤ 1 := by
  rw [aux_gt_pdf_eq]
  have h1 : Real.exp (-(y - m) ^ 2 / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg (y - m)]
  have := mul_le_mul aux_gt_c_le h1 (Real.exp_pos _).le zero_le_one
  linarith

lemma aux_gt_abs_mul_exp_le (u : ℝ) : |u| * Real.exp (-u ^ 2 / 2) ≤ 1 := by
  have h1 : |u| ≤ Real.exp (u ^ 2 / 2) := by
    have := Real.add_one_le_exp (u ^ 2 / 2)
    have : |u| ≤ u ^ 2 / 2 + 1 := by
      nlinarith [sq_abs u, sq_nonneg (|u| - 1), abs_nonneg u]
    linarith
  calc |u| * Real.exp (-u ^ 2 / 2) ≤ Real.exp (u ^ 2 / 2) * Real.exp (-u ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp [neg_div]

/-- The derivative of one Gaussian factor in the scale parameter. -/
def aux_gt_fac' (a y s : ℝ) : ℝ := gaussianPDFReal (s * a) 1 y * ((y - s * a) * a)

lemma aux_gt_fac_hasDerivAt (a y s : ℝ) :
    HasDerivAt (fun t => gaussianPDFReal (t * a) 1 y) (aux_gt_fac' a y s) s := by
  have h : (fun t => gaussianPDFReal (t * a) 1 y) =
      fun t => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y - t * a) ^ 2 / 2) := by
    funext t; exact aux_gt_pdf_eq _ _
  rw [h]
  have h2 : HasDerivAt (fun t => -(y - t * a) ^ 2 / 2) ((y - s * a) * a) s := by
    have := ((((hasDerivAt_id s).mul_const a).const_sub y).pow 2).neg.div_const 2
    refine this.congr_deriv ?_
    simp; ring
  have := (h2.exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  refine this.congr_deriv ?_
  simp only [aux_gt_fac', aux_gt_pdf_eq]; ring

lemma aux_gt_fac'_le (a y s : ℝ) : |aux_gt_fac' a y s| ≤ |a| := by
  unfold aux_gt_fac'
  rw [aux_gt_pdf_eq, abs_mul, abs_mul, abs_mul]
  have hc : |(Real.sqrt (2 * Real.pi))⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]; exact aux_gt_c_le
  have he := aux_gt_abs_mul_exp_le (y - s * a)
  rw [abs_of_pos (Real.exp_pos _)]
  calc |(Real.sqrt (2 * Real.pi))⁻¹| * Real.exp (-(y - s * a) ^ 2 / 2) * (|y - s * a| * |a|)
      = |(Real.sqrt (2 * Real.pi))⁻¹| * (|y - s * a| * Real.exp (-(y - s * a) ^ 2 / 2)) * |a| := by
        ring
    _ ≤ 1 * 1 * |a| := by gcongr
    _ = |a| := by ring

section
variable {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]

lemma aux_gt_measurable_responsePrefix (n j : ℕ) :
    Measurable (fun y : Fin n → ℝ => responsePrefix y j) := by
  apply measurable_pi_lambda
  intro i
  unfold responsePrefix
  by_cases hi : i < n
  · by_cases hj : i < j
    · simp only [hi, hj, dif_pos, if_true]; exact measurable_pi_apply _
    · simp [hi, hj]
  · simp [hi]

def aux_gt_q (P : QueryPolicy D Ω) (n : ℕ) (h : P.Seed × (Fin n → ℝ)) (j : Fin n) : Vec D :=
  P.query j (h.1, responsePrefix h.2 j)

lemma aux_gt_measurable_q (P : QueryPolicy D Ω) (n : ℕ) (j : Fin n) (i : Fin D) :
    Measurable (fun h : P.Seed × (Fin n → ℝ) => aux_gt_q P n h j i) :=
  (P.measurable_query j i).comp
    (measurable_fst.prodMk ((aux_gt_measurable_responsePrefix n j).comp measurable_snd))

lemma aux_gt_cd_eq (P : QueryPolicy D Ω) (n : ℕ) (θ : Vec D) (h : P.Seed × (Fin n → ℝ)) :
    conditionalDensity P n θ h =
      ∏ j : Fin n, gaussianPDFReal (dot (aux_gt_q P n h j) θ) 1 (h.2 j) := rfl

lemma aux_gt_measurable_cd (P : QueryPolicy D Ω) (n : ℕ) :
    Measurable (fun p : Vec D × (P.Seed × (Fin n → ℝ)) => conditionalDensity P n p.1 p.2) := by
  simp only [aux_gt_cd_eq, aux_gt_pdf_eq, dot]
  apply Finset.measurable_prod
  intro j _
  have hq : ∀ i, Measurable (fun p : Vec D × (P.Seed × (Fin n → ℝ)) => aux_gt_q P n p.2 j i) :=
    fun i => (aux_gt_measurable_q P n j i).comp measurable_snd
  fun_prop

lemma aux_gt_continuous_cd (P : QueryPolicy D Ω) (n : ℕ) (h : P.Seed × (Fin n → ℝ)) :
    Continuous (fun θ => conditionalDensity P n θ h) := by
  simp only [aux_gt_cd_eq, aux_gt_pdf_eq, dot]
  fun_prop

lemma aux_gt_prior_map (s : ℝ) :
    (gaussianPrior D 1).map (fun z => s • z) = gaussianPrior D (s ^ 2) := by
  unfold gaussianPrior
  have hfun : (fun z : Vec D => s • z) = fun z i => (fun x => s * x) (z i) := by
    funext z i; simp
  have : ∀ _ : Fin D, SigmaFinite ((gaussianReal 0 (Real.toNNReal 1)).map (fun x => s * x)) :=
    fun _ => by rw [gaussianReal_map_const_mul]; infer_instance
  rw [hfun, Measure.pi_map_pi (fun _ => (measurable_const_mul s).aemeasurable)]
  congr 1; funext i
  rw [gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext; simp [sq_nonneg]

lemma aux_gt_qd_eq (P : QueryPolicy D Ω) (n : ℕ) (s : ℝ) (h : P.Seed × (Fin n → ℝ)) :
    queryDensity P n (s ^ 2) h = ∫ z, conditionalDensity P n (s • z) h ∂gaussianPrior D 1 := by
  unfold queryDensity
  rw [← aux_gt_prior_map, integral_map (by fun_prop)
    (aux_gt_continuous_cd P n h).aestronglyMeasurable]

end

section
variable {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]

instance aux_gt_prior_prob (v : ℝ) : IsProbabilityMeasure (gaussianPrior D v) := by
  unfold gaussianPrior; infer_instance

lemma aux_gt_cd_nonneg (P : QueryPolicy D Ω) (n : ℕ) (θ : Vec D) (h : P.Seed × (Fin n → ℝ)) :
    0 ≤ conditionalDensity P n θ h :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

lemma aux_gt_cd_le_one (P : QueryPolicy D Ω) (n : ℕ) (θ : Vec D) (h : P.Seed × (Fin n → ℝ)) :
    conditionalDensity P n θ h ≤ 1 :=
  Finset.prod_le_one (fun _ _ => gaussianPDFReal_nonneg _ _ _) (fun _ _ => aux_gt_pdf_le_one _ _)

lemma aux_gt_dot_smul (q z : Vec D) (s : ℝ) : dot q (s • z) = s * dot q z := by
  unfold dot; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma aux_gt_integrable_dot (q : Vec D) : Integrable (fun z => dot q z) (gaussianPrior D 1) := by
  unfold dot gaussianPrior
  refine integrable_finsetSum _ fun i _ => ?_
  refine Integrable.const_mul ?_ _
  exact integrable_comp_eval (f := id) ((memLp_id_gaussianReal 1).integrable le_rfl)

/-- The derivative in `s` of the integrand `conditionalDensity P n (s • z) h`. -/
def aux_gt_G' (P : QueryPolicy D Ω) (n : ℕ) (h : P.Seed × (Fin n → ℝ)) (s : ℝ) (z : Vec D) : ℝ :=
  ∑ j ∈ Finset.univ, (∏ k ∈ Finset.univ.erase j,
      gaussianPDFReal (s * dot (aux_gt_q P n h k) z) 1 (h.2 k)) •
    aux_gt_fac' (dot (aux_gt_q P n h j) z) (h.2 j) s

def aux_gt_B (P : QueryPolicy D Ω) (n : ℕ) (h : P.Seed × (Fin n → ℝ)) (z : Vec D) : ℝ :=
  ∑ j : Fin n, |dot (aux_gt_q P n h j) z|

lemma aux_gt_cd_smul (P : QueryPolicy D Ω) (n : ℕ) (h : P.Seed × (Fin n → ℝ)) (s : ℝ) (z : Vec D) :
    conditionalDensity P n (s • z) h =
      ∏ j : Fin n, gaussianPDFReal (s * dot (aux_gt_q P n h j) z) 1 (h.2 j) := by
  simp only [aux_gt_cd_eq, aux_gt_dot_smul]

lemma aux_gt_G_hasDerivAt (P : QueryPolicy D Ω) (n : ℕ) (h : P.Seed × (Fin n → ℝ)) (s : ℝ)
    (z : Vec D) :
    HasDerivAt (fun t => conditionalDensity P n (t • z) h) (aux_gt_G' P n h s z) s := by
  simp only [aux_gt_cd_smul]
  exact HasDerivAt.fun_finsetProd (fun j _ => aux_gt_fac_hasDerivAt _ _ s)

lemma aux_gt_G'_le (P : QueryPolicy D Ω) (n : ℕ) (h : P.Seed × (Fin n → ℝ)) (s : ℝ) (z : Vec D) :
    ‖aux_gt_G' P n h s z‖ ≤ aux_gt_B P n h z := by
  unfold aux_gt_G' aux_gt_B
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 : |∏ k ∈ Finset.univ.erase j, gaussianPDFReal (s * dot (aux_gt_q P n h k) z) 1 (h.2 k)|
      ≤ 1 := by
    rw [abs_of_nonneg (Finset.prod_nonneg fun k _ => gaussianPDFReal_nonneg _ _ _)]
    exact Finset.prod_le_one (fun k _ => gaussianPDFReal_nonneg _ _ _)
      (fun k _ => aux_gt_pdf_le_one _ _)
  calc _ ≤ 1 * |dot (aux_gt_q P n h j) z| :=
        mul_le_mul h1 (aux_gt_fac'_le _ _ _) (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

lemma aux_gt_integrable_B (P : QueryPolicy D Ω) (n : ℕ) (h : P.Seed × (Fin n → ℝ)) :
    Integrable (aux_gt_B P n h) (gaussianPrior D 1) := by
  unfold aux_gt_B
  exact integrable_finsetSum _ fun j _ => (aux_gt_integrable_dot _).abs

lemma aux_gt_continuous_G' (P : QueryPolicy D Ω) (n : ℕ) (h : P.Seed × (Fin n → ℝ)) (s : ℝ) :
    Continuous (aux_gt_G' P n h s) := by
  unfold aux_gt_G'
  simp only [aux_gt_fac', aux_gt_pdf_eq, dot]
  fun_prop

lemma aux_gt_deriv (P : QueryPolicy D Ω) (n : ℕ) (h : P.Seed × (Fin n → ℝ)) (s : ℝ) :
    HasDerivAt (fun t => queryDensity P n (t ^ 2) h)
      (∫ z, aux_gt_G' P n h s z ∂gaussianPrior D 1) s := by
  have hfun : (fun t => queryDensity P n (t ^ 2) h) =
      fun t => ∫ z, conditionalDensity P n (t • z) h ∂gaussianPrior D 1 := by
    funext t; exact aux_gt_qd_eq P n t h
  rw [hfun]
  have hmeas : ∀ x : ℝ, AEStronglyMeasurable (fun z => conditionalDensity P n (x • z) h)
      (gaussianPrior D 1) := by
    intro x
    have hc : Continuous (fun z : Vec D => x • z) := by fun_prop
    exact ((aux_gt_continuous_cd P n h).comp hc).aestronglyMeasurable
  have hint : Integrable (fun z => conditionalDensity P n (s • z) h) (gaussianPrior D 1) := by
    refine Integrable.of_bound (hmeas s) 1 (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (aux_gt_cd_nonneg _ _ _ _)]
    exact aux_gt_cd_le_one _ _ _ _
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := aux_gt_B P n h)
    (F := fun t z => conditionalDensity P n (t • z) h) (F' := aux_gt_G' P n h) (x₀ := s)
    Filter.univ_mem (Filter.Eventually.of_forall hmeas) hint
    (aux_gt_continuous_G' P n h s).aestronglyMeasurable
    (ae_of_all _ fun z x _ => aux_gt_G'_le P n h x z) (aux_gt_integrable_B P n h)
    (ae_of_all _ fun z x _ => aux_gt_G_hasDerivAt P n h x z)).2

lemma aux_gt_deriv_le (P : QueryPolicy D Ω) (n : ℕ) (h : P.Seed × (Fin n → ℝ)) (s : ℝ) :
    ‖∫ z, aux_gt_G' P n h s z ∂gaussianPrior D 1‖ ≤ ∫ z, aux_gt_B P n h z ∂gaussianPrior D 1 :=
  norm_integral_le_of_norm_le (aux_gt_integrable_B P n h) (ae_of_all _ fun z => aux_gt_G'_le P n h s z)

lemma aux_gt_lipschitz (P : QueryPolicy D Ω) (n : ℕ) (h : P.Seed × (Fin n → ℝ)) :
    ∃ K, LipschitzWith K (fun t => queryDensity P n (t ^ 2) h) := by
  have hK : 0 ≤ ∫ z, aux_gt_B P n h z ∂gaussianPrior D 1 :=
    integral_nonneg fun z => Finset.sum_nonneg fun j _ => abs_nonneg _
  refine ⟨Real.toNNReal (∫ z, aux_gt_B P n h z ∂gaussianPrior D 1), lipschitzWith_of_nnnorm_deriv_le (fun s => (aux_gt_deriv P n h s).differentiableAt)
    fun s => ?_⟩
  rw [(aux_gt_deriv P n h s).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hK]
  exact aux_gt_deriv_le P n h s

end

section
variable {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]

lemma aux_gt_measurable_density (P : QueryPolicy D Ω) (n : ℕ) :
    Measurable (fun p : ℝ × (P.Seed × (Fin n → ℝ)) => queryDensity P n (p.1 ^ 2) p.2) := by
  have hm : Measurable (fun q : (ℝ × (P.Seed × (Fin n → ℝ))) × Vec D =>
      conditionalDensity P n (q.1.1 • q.2) q.1.2) := by
    simp only [aux_gt_cd_smul, aux_gt_pdf_eq, dot]
    apply Finset.measurable_prod
    intro j _
    have hq : ∀ i, Measurable (fun q : (ℝ × (P.Seed × (Fin n → ℝ))) × Vec D =>
        aux_gt_q P n q.1.2 j i) :=
      fun i => (aux_gt_measurable_q P n j i).comp measurable_fst.snd
    fun_prop
  have := (hm.stronglyMeasurable.integral_prod_right' (ν := gaussianPrior D 1)).measurable
  simp_rw [aux_gt_qd_eq]
  exact this

lemma aux_gt_normalized_zero (P : QueryPolicy D Ω) (n : ℕ) :
    ∫⁻ x, ENNReal.ofReal (queryDensity P n ((0 : ℝ) ^ 2) x) ∂(P.seedLaw.prod volume) = 1 := by
  have := P.seed_probability
  have h0 : ∀ x : P.Seed × (Fin n → ℝ), queryDensity P n ((0 : ℝ) ^ 2) x =
      ∏ j : Fin n, gaussianPDFReal 0 1 (x.2 j) := by
    intro x
    rw [aux_gt_qd_eq]
    simp only [aux_gt_cd_smul, zero_mul, integral_const, probReal_univ, one_smul]
  simp_rw [h0]
  rw [lintegral_prod _ (by
    refine (ENNReal.measurable_ofReal.comp ?_).aemeasurable
    simp only [aux_gt_pdf_eq]; fun_prop)]
  simp only
  rw [lintegral_const, measure_univ, mul_one]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_fintype_prod_volume_eq_prod (f := fun _ y => gaussianPDFReal 0 1 y)]
    simp [integral_gaussianPDFReal_eq_one]
  · rw [volume_pi]
    exact Integrable.fintype_prod (f := fun _ y => gaussianPDFReal 0 1 y)
      (fun _ => integrable_gaussianPDFReal 0 1)
  · exact ae_of_all _ fun y => Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

lemma aux_gt_deriv_even (f : ℝ → ℝ) : deriv (fun t => f (t ^ 2)) 0 = 0 := by
  have h := deriv_comp_neg (f := fun t => f (t ^ 2)) (x := (0 : ℝ))
  simp only [neg_sq, neg_zero] at h
  linarith

end

section
variable {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]

lemma aux_gt_nonneg_of_mem (v₀ v₁ s : ℝ) (hs : s ∈ Set.uIcc (Real.sqrt v₀) (Real.sqrt v₁)) :
    0 ≤ s := by
  rcases Set.mem_uIcc.1 hs with h | h
  · exact (Real.sqrt_nonneg _).trans h.1
  · exact (Real.sqrt_nonneg _).trans h.1

/-- The density family `s ↦ queryDensity P n (s^2)` parametrized by the standard deviation. -/
def aux_gt_family (P : QueryPolicy D Ω) (n : ℕ) (L v₀ v₁ : ℝ) (hL : IsBoundedQuery P L) :
    DensityFamily (P.Seed × (Fin n → ℝ)) (P.seedLaw.prod volume) (Real.sqrt v₀) (Real.sqrt v₁) where
  density s h := queryDensity P n (s ^ 2) h
  nonnegative s h := integral_nonneg fun θ => aux_gt_cd_nonneg P n θ h
  measurable := aux_gt_measurable_density P n
  normalized s hs := by
    rcases (aux_gt_nonneg_of_mem v₀ v₁ s hs).lt_or_eq with hpos | hzero
    · have hprob := (IncoherentPurity.Adaptive.fisher_bound P n L s hL hpos).1
      have hu := hprob.measure_univ
      unfold queryLaw at hu
      rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
    · subst hzero
      exact aux_gt_normalized_zero P n
  differentiable s _ := ae_of_all _ fun h => (aux_gt_deriv P n h s).differentiableAt
  absolutelyContinuous := ae_of_all _ fun h => by
    obtain ⟨K, hK⟩ := aux_gt_lipschitz P n h
    exact hK.lipschitzOnWith.absolutelyContinuousOnInterval

lemma aux_gt_fisher_le (P : QueryPolicy D Ω) (n : ℕ) (L v₀ v₁ : ℝ) (hL : IsBoundedQuery P L)
    (s : ℝ) (hs : s ∈ Set.uIcc (Real.sqrt v₀) (Real.sqrt v₁)) :
    densityFisher (aux_gt_family P n L v₀ v₁ hL) s ≤ ENNReal.ofReal (4 * (n : ℝ) * L ^ 2) := by
  rcases (aux_gt_nonneg_of_mem v₀ v₁ s hs).lt_or_eq with hpos | hzero
  · exact (IncoherentPurity.Adaptive.fisher_bound P n L s hL hpos).2
  · subst hzero
    have : ∀ x, densityScore (aux_gt_family P n L v₀ v₁ hL) 0 x = 0 := fun x =>
      aux_gt_deriv_even (fun u => Real.log (queryDensity P n u x))
    simp [densityFisher, this]

end

theorem solution {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : QueryPolicy D Ω)
    (n : ℕ) (L v₀ v₁ : ℝ) (hL : IsBoundedQuery P L) (hv₀ : 0 ≤ v₀) (hv₁ : 0 ≤ v₁) :
  totalVariation (queryLaw P n v₀) (queryLaw P n v₁) ≤
    ENNReal.ofReal (L * Real.sqrt n * |Real.sqrt v₁ - Real.sqrt v₀|) := by
  set F := aux_gt_family P n L v₀ v₁ hL with hF
  have hlaw : ∀ v, 0 ≤ v → densityLaw F (Real.sqrt v) = queryLaw P n v := by
    intro v hv
    show (P.seedLaw.prod volume).withDensity
      (fun x => ENNReal.ofReal (queryDensity P n (Real.sqrt v ^ 2) x)) = _
    rw [Real.sq_sqrt hv]; rfl
  have htv := IncoherentPurity.Adaptive.fisher_tv _ _ _ F
    (fun s hs => (aux_gt_fisher_le P n L v₀ v₁ hL s hs).trans_lt ENNReal.ofReal_lt_top)
  rw [hlaw v₀ hv₀, hlaw v₁ hv₁] at htv
  refine htv.trans ?_
  have hL0 := hL.1
  have hsq : Real.sqrt (4 * (n : ℝ) * L ^ 2) = 2 * L * Real.sqrt n := by
    rw [show 4 * (n : ℝ) * L ^ 2 = (2 * L * Real.sqrt n) ^ 2 by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring]
    exact Real.sqrt_sq (by positivity)
  calc (1 / 2 : ℝ≥0∞) * ∫⁻ s in Set.uIcc (Real.sqrt v₀) (Real.sqrt v₁), densityFisher F s ^ (1 / 2 : ℝ)
      ≤ (1 / 2 : ℝ≥0∞) * ∫⁻ s in Set.uIcc (Real.sqrt v₀) (Real.sqrt v₁),
          ENNReal.ofReal (4 * (n : ℝ) * L ^ 2) ^ (1 / 2 : ℝ) := by
        gcongr (1 / 2 : ℝ≥0∞) * ?_
        refine setLIntegral_mono' (measurableSet_uIcc (a := Real.sqrt v₀) (b := Real.sqrt v₁)) fun s hs => ?_
        exact ENNReal.rpow_le_rpow (aux_gt_fisher_le P n L v₀ v₁ hL s hs) (by norm_num)
    _ = ENNReal.ofReal (L * Real.sqrt n * |Real.sqrt v₁ - Real.sqrt v₀|) := by
        rw [setLIntegral_const, Real.volume_interval,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow, hsq,
          ← ENNReal.ofReal_mul (by positivity),
          show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by simp, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring
