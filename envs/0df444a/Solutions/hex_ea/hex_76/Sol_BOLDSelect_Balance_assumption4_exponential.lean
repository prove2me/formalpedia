-- Prove2me | solution 1 for BOLDSelect.Balance.assumption4_exponential
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T04:03:08.55017+00:00
-- url     : https://prove2.me/submissions/14f2c525-5f81-476c-b705-1c47b4b81846

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

/-- the moment generating integral of the exponential law with rate `r` -/
lemma exp_lintegral (r γ : ℝ) (hr : 0 < r) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (γ * x)) ∂(expMeasure r) =
      ∫⁻ x in Ici 0, ENNReal.ofReal (r * Real.exp ((γ - r) * x)) := by
  unfold expMeasure gammaMeasure
  have hm : Measurable (gammaPDF 1 r) := (measurable_gammaPDFReal 1 r).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ hm (by fun_prop)]
  rw [← lintegral_indicator measurableSet_Ici]
  congr 1
  funext x
  simp only [Pi.mul_apply, indicator]
  have : gammaPDF 1 r x = exponentialPDF r x := rfl
  rw [this, exponentialPDF_eq]
  by_cases h : 0 ≤ x
  · have h' : x ∈ Ici (0:ℝ) := h
    rw [if_pos h, if_pos h', ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
    congr 2; ring_nf
  · have h' : x ∉ Ici (0:ℝ) := h
    rw [if_neg h, if_neg h']; simp

lemma exp_lintegral_lt (r γ : ℝ) (hr : 0 < r) (hγ : γ < r) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (γ * x)) ∂(expMeasure r) = ENNReal.ofReal (r / (r - γ)) := by
  rw [exp_lintegral r γ hr]
  have hint : IntegrableOn (fun x => r * Real.exp ((γ - r) * x)) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul r
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall (fun x => by positivity))]
  rw [integral_Ici_eq_integral_Ioi, integral_const_mul, integral_exp_mul_Ioi (by linarith)]
  congr 1
  simp only [mul_zero, Real.exp_zero]
  have : r - γ ≠ 0 := by linarith
  have : γ - r ≠ 0 := by linarith
  rw [neg_div]
  have e : -(1 / (γ - r)) = 1 / (r - γ) := by rw [← one_div_neg_eq_neg_one_div]; congr 1; ring
  rw [e, mul_one_div]

lemma exp_lintegral_ge (r γ : ℝ) (hr : 0 < r) (hγ : r ≤ γ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (γ * x)) ∂(expMeasure r) = ⊤ := by
  rw [exp_lintegral r γ hr, eq_top_iff]
  calc (⊤ : ℝ≥0∞) = ∫⁻ x in Ici (0:ℝ), ENNReal.ofReal r := by
        rw [setLIntegral_const, Real.volume_Ici, ENNReal.mul_top (by simpa using hr)]
    _ ≤ ∫⁻ x in Ici 0, ENNReal.ofReal (r * Real.exp ((γ - r) * x)) := by
        refine setLIntegral_mono (by fun_prop) (fun x hx => ?_)
        apply ENNReal.ofReal_le_ofReal
        have : 1 ≤ Real.exp ((γ - r) * x) := Real.one_le_exp (mul_nonneg (by linarith) hx)
        nlinarith

lemma exp_logMGF (r γ : ℝ) (hr : 0 < r) :
    BellWilliams2001.ThresholdPolicy.logMGF (expMeasure r) id γ =
      if γ < r then ((Real.log (r / (r - γ)) : ℝ) : EReal) else ⊤ := by
  unfold BellWilliams2001.ThresholdPolicy.logMGF
  simp only [id]
  split_ifs with h
  · rw [exp_lintegral_lt r γ hr h, ENNReal.log_ofReal_of_pos (div_pos hr (by linarith))]
  · rw [exp_lintegral_ge r γ hr (not_lt.1 h), ENNReal.log_top]

lemma exp_sup_pos (r u : ℝ) (hr : 0 < r) (hu : 0 < u) :
    (⨆ γ : ℝ, ((γ * u : ℝ) : EReal) - BellWilliams2001.ThresholdPolicy.logMGF (expMeasure r) id γ) =
      ((u * r - 1 - Real.log (u * r) : ℝ) : EReal) := by
  apply le_antisymm
  · refine iSup_le fun γ => ?_
    rw [exp_logMGF r γ hr]
    split_ifs with h
    · rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      have ht : 0 < (r - γ) * u := mul_pos (by linarith) hu
      have e : Real.log (r / (r - γ)) = Real.log (u * r) - Real.log ((r - γ) * u) := by
        rw [← Real.log_div (by positivity) ht.ne']
        congr 1; field_simp
      rw [e]
      have := Real.log_le_sub_one_of_pos ht
      nlinarith
    · simp
  · refine le_trans (le_of_eq ?_) (le_iSup _ (r - 1 / u))
    rw [exp_logMGF r _ hr, if_pos (by have := one_div_pos.2 hu; linarith), ← EReal.coe_sub]
    congr 1
    have e : r / (r - (r - 1 / u)) = u * r := by field_simp; ring
    rw [e]
    field_simp

lemma exp_sup_nonpos (r u : ℝ) (hr : 0 < r) (hu : u ≤ 0) :
    (⨆ γ : ℝ, ((γ * u : ℝ) : EReal) - BellWilliams2001.ThresholdPolicy.logMGF (expMeasure r) id γ) = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  set γ := r - r * Real.exp (|y| + 1) with hγ
  have he : 1 ≤ Real.exp (|y| + 1) := Real.one_le_exp (by positivity)
  have hγ0 : γ ≤ 0 := by rw [hγ]; nlinarith
  have hγr : γ < r := by rw [hγ]; have := Real.exp_pos (|y| + 1); nlinarith
  refine lt_of_lt_of_le ?_ (le_iSup _ γ)
  rw [exp_logMGF r γ hr, if_pos hγr, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
  have e : r / (r - γ) = Real.exp (-(|y| + 1)) := by
    rw [hγ, Real.exp_neg]; field_simp; ring
  rw [e, Real.log_exp]
  have : 0 ≤ γ * u := mul_nonneg_of_nonpos_of_nonpos hγ0 hu
  have := le_abs_self y
  linarith

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem rateI_exponential {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then expMeasure θ⁻¹ else Measure.dirac θ)
    (x : Fin M) (u θ : ℝ) (hθ : 0 < θ) :
    rateI Fam x u θ = if 0 < u then ((u / θ - 1 - Real.log (u / θ) : ℝ) : EReal) else ⊤ := by
  unfold rateI BellWilliams2001.ThresholdPolicy.legendre
  rw [hFam, if_pos hθ]
  split_ifs with hu
  · rw [exp_sup_pos θ⁻¹ u (inv_pos.2 hθ) hu, div_eq_mul_inv]
  · exact exp_sup_nonpos θ⁻¹ u (inv_pos.2 hθ) (not_lt.1 hu)

open Filter Topology

namespace BOLDSelect.Balance

lemma exp_pdf_mul (r x : ℝ) (hr : 0 < r) :
    (gammaPDF 1 r x).toReal • x = indicator (Ioi 0) (fun x => r * (x * Real.exp (-(r * x)))) x := by
  have : gammaPDF 1 r x = exponentialPDF r x := rfl
  rw [this, exponentialPDF_eq, smul_eq_mul]
  by_cases h : 0 < x
  · rw [if_pos h.le, indicator_of_mem (show x ∈ Ioi (0:ℝ) from h),
      ENNReal.toReal_ofReal (by positivity)]; ring
  · rw [indicator_of_notMem (show x ∉ Ioi (0:ℝ) from h)]
    by_cases h0 : x = 0
    · subst h0; simp
    · rw [if_neg (fun h' => h (lt_of_le_of_ne h' (Ne.symm h0)))]; simp

lemma exp_integrableOn (r : ℝ) (hr : 0 < r) :
    IntegrableOn (fun x : ℝ => r * (x * Real.exp (-(r * x)))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := r) (by norm_num)
    (by norm_num) hr
  have h2 : IntegrableOn (fun x : ℝ => r * (x ^ (1:ℝ) * Real.exp (-r * x ^ (1:ℝ)))) (Ioi 0) :=
    h.const_mul r
  exact IntegrableOn.congr_fun h2 (fun x _ => by simp [Real.rpow_one]) measurableSet_Ioi

lemma exp_pdf_meas (r : ℝ) : Measurable (gammaPDF 1 r) := (measurable_gammaPDFReal 1 r).ennreal_ofReal

lemma exp_integrable (r : ℝ) (hr : 0 < r) : Integrable id (expMeasure r) := by
  unfold expMeasure gammaMeasure
  rw [integrable_withDensity_iff_integrable_smul' (exp_pdf_meas r)
    (Eventually.of_forall (fun x => ENNReal.ofReal_lt_top))]
  have : (fun x => (gammaPDF 1 r x).toReal • id x) =
      indicator (Ioi 0) (fun x => r * (x * Real.exp (-(r * x)))) := by
    funext x; exact exp_pdf_mul r x hr
  rw [this, integrable_indicator_iff measurableSet_Ioi]
  exact exp_integrableOn r hr

lemma exp_mean (r : ℝ) (hr : 0 < r) : ∫ x, x ∂(expMeasure r) = 1 / r := by
  unfold expMeasure gammaMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (exp_pdf_meas r)
    (Eventually.of_forall (fun x => ENNReal.ofReal_lt_top))]
  have : (fun x => (gammaPDF 1 r x).toReal • x) =
      indicator (Ioi 0) (fun x => r * (x * Real.exp (-(r * x)))) := by
    funext x; exact exp_pdf_mul r x hr
  rw [this, integral_indicator measurableSet_Ioi, integral_const_mul]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := r) (by norm_num) hr
  have e : ∫ x in Ioi (0:ℝ), x * Real.exp (-(r * x)) = ∫ t in Ioi (0:ℝ), t ^ ((2:ℝ) - 1) * Real.exp (-(r * t)) := by
    congr 1; funext t; norm_num
  rw [e, h, Real.Gamma_two, mul_one, Real.rpow_two]
  field_simp

lemma exp_Iic_zero (r : ℝ) : expMeasure r (Iic 0) = 0 := by
  unfold expMeasure gammaMeasure
  rw [withDensity_apply _ measurableSet_Iic, ← Measure.restrict_congr_set Iio_ae_eq_Iic]
  exact lintegral_exponentialPDF_of_nonpos (le_refl 0)

lemma expφ_le (u θ : ℝ) (hu : 0 < u) (hθ : 0 < θ) : u / θ - 1 - Real.log (u / θ) ≤ (u - θ) ^ 2 / (u * θ) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hθ hu)
  rw [Real.log_div hθ.ne' hu.ne'] at h
  rw [Real.log_div hu.ne' hθ.ne']
  have e : (u - θ) ^ 2 / (u * θ) = u / θ - 1 + (θ / u - 1) := by field_simp; ring
  rw [e]; linarith

lemma expφ_ge_sq (u θ : ℝ) (hu : 0 < u) (hθ : 0 < θ) :
    (Real.sqrt (u / θ) - 1) ^ 2 ≤ u / θ - 1 - Real.log (u / θ) := by
  have ht : 0 < u / θ := div_pos hu hθ
  set t := u / θ
  have hs0 : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hlog : Real.log t = 2 * Real.log (Real.sqrt t) := by
    rw [Real.log_sqrt ht.le]; ring
  have := Real.log_le_sub_one_of_pos hs0
  rw [hlog]; nlinarith

lemma expφ_lower (u θ ε B : ℝ) (hu : 0 < u) (hθ : 0 < θ) (hθB : θ ≤ B) (hε0 : 0 < ε)
    (hε : ε < |u - θ|) : min (ε ^ 2 / (9 * B ^ 2)) 1 ≤ u / θ - 1 - Real.log (u / θ) := by
  have hB : 0 < B := lt_of_lt_of_le hθ hθB
  refine le_trans ?_ (expφ_ge_sq u θ hu hθ)
  have ht : 0 < u / θ := div_pos hu hθ
  set s := Real.sqrt (u / θ) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = u / θ := Real.sq_sqrt ht.le
  by_cases h2 : s ≤ 2
  · refine le_trans (min_le_left _ _) ?_
    -- `(s-1)^2 (s+1)^2 = ((u-θ)/θ)^2 ≥ ε^2/B^2`
    have hdiff : (s - 1) ^ 2 * (s + 1) ^ 2 = ((u - θ) / θ) ^ 2 := by
      have : (s - 1) * (s + 1) = (u - θ) / θ := by
        rw [show (s - 1) * (s + 1) = s ^ 2 - 1 by ring, hsq]; field_simp
      rw [← this]; ring
    have hq : ε ^ 2 / B ^ 2 ≤ ((u - θ) / θ) ^ 2 := by
      rw [div_pow, ← sq_abs (u - θ)]
      apply div_le_div₀ (by positivity) (pow_le_pow_left₀ hε0.le hε.le 2) (by positivity)
        (pow_le_pow_left₀ hθ.le hθB 2)
    have h9 : (s + 1) ^ 2 ≤ 9 := by nlinarith
    have hpos : 0 < (s + 1) ^ 2 := by positivity
    rw [div_le_iff₀ (by positivity)]
    have : ε ^ 2 / B ^ 2 * B ^ 2 = ε ^ 2 := by field_simp
    have h3 : ε ^ 2 ≤ ((u - θ) / θ) ^ 2 * B ^ 2 := by
      have := mul_le_mul_of_nonneg_right hq (sq_nonneg B); linarith
    nlinarith [sq_nonneg (s - 1)]
  · refine le_trans (min_le_right _ _) ?_
    nlinarith

lemma expD_lower (u θ ε B : ℝ) (hu : 0 < u) (hθ : 0 < θ) (hθB : θ ≤ B) (hε0 : 0 < ε)
    (hε : ε < |u - θ|) : min (ε / (2 * B ^ 2)) (1 / (2 * B)) ≤ |1 / θ - 1 / u| := by
  have hB : 0 < B := lt_of_lt_of_le hθ hθB
  have e : |1 / θ - 1 / u| = |u - θ| / (u * θ) := by
    rw [show 1 / θ - 1 / u = (u - θ) / (u * θ) by field_simp, abs_div,
      abs_of_pos (by positivity : 0 < u * θ)]
  rw [e]
  by_cases h : u ≤ 2 * B
  · refine le_trans (min_le_left _ _) ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : u * θ ≤ 2 * B * B := mul_le_mul h hθB hθ.le (by positivity)
    nlinarith
  · refine le_trans (min_le_right _ _) ?_
    push Not at h
    have h1 : u / 2 ≤ |u - θ| := by
      rw [abs_of_pos (by linarith)]; linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

section family

variable {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
  (hFam : ∀ x θ, Fam x θ = if 0 < θ then expMeasure θ⁻¹ else Measure.dirac θ)
include hFam

noncomputable def expφ (u θ : ℝ) : ℝ := u / θ - 1 - Real.log (u / θ)

lemma exf_rateI_pos (x : Fin M) (u θ : ℝ) (hu : 0 < u) (hθ : 0 < θ) :
    rateI Fam x u θ = ((expφ u θ : ℝ) : EReal) := by
  rw [rateI_exponential Fam hFam x u θ hθ, if_pos hu]; rfl

lemma exf_rateI_top_u (x : Fin M) (u θ : ℝ) (hu : u ≤ 0) (hθ : 0 < θ) :
    rateI Fam x u θ = ⊤ := by
  rw [rateI_exponential Fam hFam x u θ hθ, if_neg (not_lt.2 hu)]

lemma exf_rateI_top_θ (x : Fin M) (u θ : ℝ) (hθ : θ ≤ 0) (hne : u ≠ θ) :
    rateI Fam x u θ = ⊤ := by
  unfold rateI BellWilliams2001.ThresholdPolicy.legendre BellWilliams2001.ThresholdPolicy.logMGF
  rw [hFam, if_neg (not_lt.2 hθ)]
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  refine lt_of_lt_of_le ?_ (le_iSup _ ((|y| + 1) / (u - θ)))
  rw [lintegral_dirac' _ (by fun_prop), id, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
    ← EReal.coe_sub, EReal.coe_lt_coe_iff]
  have hd : u - θ ≠ 0 := sub_ne_zero.2 hne
  have : (|y| + 1) / (u - θ) * u - (|y| + 1) / (u - θ) * θ = |y| + 1 := by
    field_simp
  rw [this]; linarith [le_abs_self y]

lemma exf_effDom (x : Fin M) : effDom Fam x = {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := by
  apply Subset.antisymm
  · intro p hp
    have hS : {q : ℝ × ℝ | rateI Fam x q.1 q.2 ≠ ⊤} ∈ 𝓝 p := mem_interior_iff_mem_nhds.1 hp
    have hp' : rateI Fam x p.1 p.2 ≠ ⊤ := mem_of_mem_nhds hS
    by_cases hθ : 0 < p.2
    · refine ⟨?_, hθ⟩
      by_contra hu
      exact hp' (exf_rateI_top_u Fam hFam x p.1 p.2 (not_lt.1 hu) hθ)
    · exfalso
      by_cases hne : p.1 = p.2
      · -- move `θ` slightly down
        have hcont : Continuous (fun t : ℝ => (p.1, p.2 - t)) := by fun_prop
        have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (p.1, p.2 - t) ∈ {q : ℝ × ℝ | rateI Fam x q.1 q.2 ≠ ⊤} := by
          apply hcont.continuousAt.preimage_mem_nhds
          simpa using hS
        obtain ⟨t, ht, ht0⟩ := (hev.filter_mono nhdsWithin_le_nhds |>.and
          (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
        have ht0' : 0 < t := ht0
        exact ht (exf_rateI_top_θ Fam hFam x p.1 (p.2 - t) (by linarith [not_lt.1 hθ])
          (by rw [hne]; linarith))
      · exact hp' (exf_rateI_top_θ Fam hFam x p.1 p.2 (not_lt.1 hθ) hne)
  · intro p hp
    have hO : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
      (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
    refine interior_mono ?_ (hO.interior_eq.symm ▸ hp)
    intro q hq
    rw [Set.mem_ofPred_eq, exf_rateI_pos Fam hFam x q.1 q.2 hq.1 hq.2]
    exact EReal.coe_ne_top _

lemma exf_rateD (x : Fin M) (u θ : ℝ) (hu : 0 < u) (hθ : 0 < θ) :
    rateD Fam x u θ = 1 / θ - 1 / u := by
  have hloc : (fun v => (rateI Fam x v θ).toReal) =ᶠ[𝓝 u] fun v => v / θ - 1 - Real.log (v / θ) := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    rw [exf_rateI_pos Fam hFam x v θ hv hθ, EReal.toReal_coe]; rfl
  unfold rateD
  rw [hloc.deriv_eq]
  have hd : HasDerivAt (fun v => v / θ - 1 - Real.log (v / θ)) (1 / θ - (1 / θ) / (u / θ)) u := by
    have h1 : HasDerivAt (fun v => v / θ) (1 / θ) u := by
      simpa using (hasDerivAt_id u).div_const θ
    exact (h1.sub_const 1).sub (h1.log (by positivity))
  rw [hd.deriv]
  field_simp

lemma exf_rateD_hasDeriv (x : Fin M) (u θ : ℝ) (hu : 0 < u) (hθ : 0 < θ) :
    HasDerivAt (fun v => rateD Fam x v θ) (1 / u ^ 2) u := by
  have hloc : (fun v => rateD Fam x v θ) =ᶠ[𝓝 u] fun v => 1 / θ - 1 / v := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    exact exf_rateD Fam hFam x v θ hv hθ
  refine HasDerivAt.congr_of_eventuallyEq ?_ hloc
  have := (hasDerivAt_inv hu.ne').const_sub (1 / θ)
  simpa [one_div] using this

end family

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem assumptions_exponential {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then expMeasure θ⁻¹ else Measure.dirac θ)
    (μ a b : Fin M → ℝ) (ha : ∀ x, 0 < a x) (hH : ∀ x, a x < b x ∧ μ x ∈ Ioo (a x) (b x)) :
    (∀ x θ, IsProbabilityMeasure (Fam x θ)) ∧
    ParameterSpace Fam μ (fun _ => Ioi 0) a b ∧
    Assumption1 Fam a b ∧ Assumption2 Fam a b ∧ Assumption3 Fam ∧
    (∀ x, ∃ D2 : ℝ → ℝ → ℝ,
      (∀ θ u, (u, θ) ∈ effDom Fam x →
        HasDerivAt (fun v => rateD Fam x v θ) (D2 u θ) u ∧ 0 < D2 u θ) ∧
      ∀ q ∈ Ioi (0 : ℝ), ContinuousAt (fun p : ℝ × ℝ => D2 p.1 p.2) (q, q)) := by
  have hED : ∀ x, effDom Fam x = {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := exf_effDom Fam hFam
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- probability measures
    intro x θ
    rw [hFam]
    split_ifs with h
    · exact isProbabilityMeasure_expMeasure (inv_pos.2 h)
    · infer_instance
  · -- the parameter-space convention
    refine ⟨fun x => ⟨isOpen_Ioi, ordConnected_Ioi, fun t ht => lt_of_lt_of_le (ha x) ht.1, ?_⟩,
      fun x θ hθ => ?_, fun x y θ hθ θ' hθ' u hu => ?_⟩
    · have hμ : 0 < μ x := (ha x).trans (hH x).2.1
      rw [hFam, if_pos hμ, compl_Ioi]
      exact exp_Iic_zero _
    · have hθ' : 0 < θ := hθ
      rw [hFam, if_pos hθ']
      refine ⟨exp_integrable _ (inv_pos.2 hθ'), ?_⟩
      rw [exp_mean _ (inv_pos.2 hθ'), one_div, inv_inv]
    · rw [hED x]
      have h1 : 0 < θ := hθ
      have h2 : 0 < θ' := hθ'
      refine ⟨?_, h1⟩
      rcases le_total θ θ' with h | h
      · rw [uIcc_of_le h] at hu; exact lt_of_lt_of_le h1 hu.1
      · rw [uIcc_of_ge h] at hu; exact lt_of_lt_of_le h2 hu.1
  · -- Assumption 1
    intro x ε hε
    set B := b x
    have hB : 0 < B := (ha x).trans (hH x).1
    refine ⟨min (min (ε ^ 2 / (9 * B ^ 2)) 1) (min (ε / (2 * B ^ 2)) (1 / (2 * B))),
      lt_min (lt_min (by positivity) one_pos) (lt_min (by positivity) (by positivity)), ?_⟩
    intro θ hθ u hu
    have hθ0 : 0 < θ := lt_of_lt_of_le (ha x) hθ.1
    constructor
    · by_cases hu0 : 0 < u
      · rw [exf_rateI_pos Fam hFam x u θ hu0 hθ0, EReal.coe_le_coe_iff]
        exact le_trans (min_le_left _ _) (expφ_lower u θ ε B hu0 hθ0 hθ.2 hε hu)
      · rw [exf_rateI_top_u Fam hFam x u θ (not_lt.1 hu0) hθ0]; exact le_top
    · intro hd
      rw [hED x] at hd
      rw [exf_rateD Fam hFam x u θ hd.1 hθ0]
      exact le_trans (min_le_right _ _) (expD_lower u θ ε B hd.1 hθ0 hθ.2 hε hu)
  · -- Assumption 2
    intro x
    refine ⟨fun θ _ u hd => ?_, fun ε hε => ?_⟩
    · rw [hED x] at hd
      obtain ⟨hu, hθ⟩ := hd
      have hO : {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} ∈ 𝓝 (u, θ) :=
        ((isOpen_lt continuous_const continuous_fst).inter
          (isOpen_lt continuous_const continuous_snd)).mem_nhds ⟨hu, hθ⟩
      constructor
      · have hev : (fun p : ℝ × ℝ => ((p.1 / p.2 - 1 - Real.log (p.1 / p.2) : ℝ) : EReal)) =ᶠ[𝓝 (u, θ)]
            (fun p : ℝ × ℝ => rateI Fam x p.1 p.2) := by
          filter_upwards [hO] with p hp
          rw [exf_rateI_pos Fam hFam x p.1 p.2 hp.1 hp.2]; rfl
        refine ContinuousAt.congr ?_ hev
        apply continuous_coe_real_ereal.continuousAt.comp
        have c1 : ContinuousAt (fun p : ℝ × ℝ => p.1 / p.2) (u, θ) :=
          continuousAt_fst.div continuousAt_snd hθ.ne'
        exact (c1.sub continuousAt_const).sub (c1.log (div_pos hu hθ).ne')
      · have hev : (fun p : ℝ × ℝ => 1 / p.2 - 1 / p.1) =ᶠ[𝓝 (u, θ)]
            (fun p : ℝ × ℝ => rateD Fam x p.1 p.2) := by
          filter_upwards [hO] with p hp
          rw [exf_rateD Fam hFam x p.1 p.2 hp.1 hp.2]
        refine ContinuousAt.congr ?_ hev
        exact (continuousAt_const.div continuousAt_snd hθ.ne').sub
          (continuousAt_const.div continuousAt_fst hu.ne')
    · set A := a x
      have hA : 0 < A := ha x
      refine ⟨min (A / 2) (min (A * ε / 4) (A ^ 2 * ε / 4)), by positivity, ?_⟩
      intro θ hθ u hu
      have hθA : A ≤ θ := hθ.1
      have hθ0 : 0 < θ := lt_of_lt_of_le hA hθA
      have hδ1 : |u - θ| < A / 2 := lt_of_lt_of_le hu (min_le_left _ _)
      have hδ2 : |u - θ| < A * ε / 4 := lt_of_lt_of_le hu ((min_le_right _ _).trans (min_le_left _ _))
      have hδ3 : |u - θ| < A ^ 2 * ε / 4 := lt_of_lt_of_le hu ((min_le_right _ _).trans (min_le_right _ _))
      have hu' := abs_lt.1 hδ1
      have huA : A / 2 < u := by linarith
      have hu0 : 0 < u := by linarith
      have huθ : A ^ 2 / 2 ≤ u * θ := by nlinarith
      constructor
      · rw [exf_rateI_pos Fam hFam x u θ hu0 hθ0, EReal.coe_lt_coe_iff]
        refine lt_of_le_of_lt (expφ_le u θ hu0 hθ0) ?_
        rw [div_lt_iff₀ (by positivity)]
        have h1 : (u - θ) ^ 2 ≤ |u - θ| * (A / 2) := by
          rw [← sq_abs]; nlinarith [abs_nonneg (u - θ)]
        have h2 : |u - θ| * (A / 2) < A * ε / 4 * (A / 2) :=
          mul_lt_mul_of_pos_right hδ2 (by positivity)
        nlinarith
      · rw [exf_rateD Fam hFam x u θ hu0 hθ0]
        have e : |1 / θ - 1 / u| = |u - θ| / (u * θ) := by
          rw [show 1 / θ - 1 / u = (u - θ) / (u * θ) by field_simp, abs_div,
            abs_of_pos (by positivity : 0 < u * θ)]
        rw [e, div_lt_iff₀ (by positivity)]
        nlinarith
  · -- Assumption 3
    intro x y
    refine ⟨1, one_pos, fun u θ _ hx hy => ?_⟩
    rw [hED x] at hx
    rw [exf_rateD Fam hFam x u θ hx.1 hx.2, exf_rateD Fam hFam y θ u hx.2 hx.1, one_mul, ← abs_neg]
    apply le_of_eq; congr 1; ring
  · -- curvature
    intro x
    refine ⟨fun u _ => 1 / u ^ 2, fun θ u hd => ?_, fun q hq => ?_⟩
    · rw [hED x] at hd
      exact ⟨exf_rateD_hasDeriv Fam hFam x u θ hd.1 hd.2, by have := hd.1; positivity⟩
    · have hq' : (0:ℝ) < q := hq
      exact continuousAt_const.div (continuousAt_fst.pow 2) (by simp; exact hq'.ne')

namespace BOLDSelect.Balance

section family

variable {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
  (hFam : ∀ x θ, Fam x θ = if 0 < θ then expMeasure θ⁻¹ else Measure.dirac θ)
include hFam

lemma exf_dI_dθ (x : Fin M) (u θ : ℝ) (hu : 0 < u) (hθ : 0 < θ) :
    deriv (fun t => (rateI Fam x u t).toReal) θ = -(u / θ ^ 2) + 1 / θ := by
  have hloc : (fun t => (rateI Fam x u t).toReal) =ᶠ[𝓝 θ]
      fun t => u * t⁻¹ - 1 - (Real.log u - Real.log t) := by
    filter_upwards [Ioi_mem_nhds hθ] with t ht
    rw [exf_rateI_pos Fam hFam x u t hu ht, EReal.toReal_coe]
    unfold expφ
    rw [Real.log_div hu.ne' (ne_of_gt ht), div_eq_mul_inv]
  rw [hloc.deriv_eq]
  have h1 : HasDerivAt (fun t => u * t⁻¹) (u * (-(θ ^ 2)⁻¹)) θ :=
    (hasDerivAt_inv hθ.ne').const_mul u
  have h2 : HasDerivAt (fun t => Real.log u - Real.log t) (-(θ⁻¹)) θ := by
    simpa using (Real.hasDerivAt_log hθ.ne').const_sub (Real.log u)
  have hd : HasDerivAt (fun t => u * t⁻¹ - 1 - (Real.log u - Real.log t))
      (u * (-(θ ^ 2)⁻¹) - -(θ⁻¹)) θ := (h1.sub_const 1).sub h2
  rw [hd.deriv]
  field_simp
  ring

lemma exf_dD_dθ (x : Fin M) (u θ : ℝ) (hu : 0 < u) (hθ : 0 < θ) :
    deriv (fun t => rateD Fam x u t) θ = -(1 / θ ^ 2) := by
  have hloc : (fun t => rateD Fam x u t) =ᶠ[𝓝 θ] fun t => t⁻¹ - 1 / u := by
    filter_upwards [Ioi_mem_nhds hθ] with t ht
    rw [exf_rateD Fam hFam x u t hu ht, one_div]
  rw [hloc.deriv_eq, ((hasDerivAt_inv hθ.ne').sub_const (1 / u)).deriv]
  ring

end family

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then expMeasure θ⁻¹ else Measure.dirac θ) :
    Assumption4 Fam := by
  intro x
  have hED := exf_effDom Fam hFam x
  have hne : ∀ p ∈ effDom Fam x, p.2 ≠ 0 := fun p hp => by
    rw [hED] at hp; exact hp.2.ne'
  constructor
  · have hg : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => -(p.1 / p.2 ^ 2) + 1 / p.2) (effDom Fam x) := by
      apply ContDiffOn.add
      · exact (contDiffOn_fst.div (contDiffOn_snd.pow 2) (fun p hp => pow_ne_zero 2 (hne p hp))).neg
      · exact contDiffOn_const.div contDiffOn_snd hne
    refine hg.congr (fun p hp => ?_)
    have hp' := hp; rw [hED] at hp'
    exact exf_dI_dθ Fam hFam x p.1 p.2 hp'.1 hp'.2
  · have hg : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => -(1 / p.2 ^ 2)) (effDom Fam x) :=
      (contDiffOn_const.div (contDiffOn_snd.pow 2) (fun p hp => pow_ne_zero 2 (hne p hp))).neg
    refine hg.congr (fun p hp => ?_)
    have hp' := hp; rw [hED] at hp'
    exact exf_dD_dθ Fam hFam x p.1 p.2 hp'.1 hp'.2
