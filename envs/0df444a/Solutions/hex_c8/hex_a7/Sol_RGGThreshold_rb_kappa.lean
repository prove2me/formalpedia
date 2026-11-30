-- Prove2me | solution 1 for RGGThreshold.rb_kappa
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:38:56.682771+00:00
-- url     : https://prove2.me/submissions/3e0ee65e-d1ab-4802-97b7-07bc00096f11

import Mathlib
import Definitions.hex_1e.hex_e6.Def_RGGThreshold_routeB
import Definitions.hex_c1.hex_dc.Def_RGGDetect_erLaw
import Definitions.hex_97.hex_35.Def_IsingLTL_BeliefProp_TVDist
import Theorems.hex_1b.hex_45.Thm_RecGaussColoring_Main_fact_2_3
import Theorems.hex_c9.hex_27.Thm_BanditAlgorithm_standardGaussian_mills_lower_bound

open MeasureTheory ProbabilityTheory

namespace RBA_kappa

open RGGThreshold

lemma cdf_real (t : ℝ) : gaussCDF t = (gaussianReal 0 1).real (Set.Iic t) := by
  unfold gaussCDF; exact cdf_eq_real _ t

lemma tail_real (t : ℝ) : 1 - gaussCDF t = (gaussianReal 0 1).real (Set.Ioi t) := by
  rw [cdf_real, ← Set.compl_Iic, measureReal_compl measurableSet_Iic]; simp

lemma phiTail_eq (t : ℝ) : RecGaussColoring.Main.PhiTail t = 1 - gaussCDF t := rfl

lemma pdf_eq (t : ℝ) : gaussPDF t = Real.exp (-t ^ 2 / 2) / Real.sqrt (2 * Real.pi) := by
  unfold gaussPDF; rw [gaussianPDFReal_def]; simp; ring

lemma cdf_zero : gaussCDF 0 = 1 / 2 := by
  haveI := nullSingletonClass_gaussianReal (μ := (0:ℝ)) (v := 1) one_ne_zero
  set μ := gaussianReal (0:ℝ) 1
  have hsym : μ.real (Set.Iic 0) = μ.real (Set.Ici 0) := by
    have hm : μ.map (fun x : ℝ => -x) = μ := by
      simp only [μ]; rw [gaussianReal_map_neg]; simp
    have : μ.real (Set.Ici 0) = (μ.map (fun x : ℝ => -x)).real (Set.Iic 0) := by
      rw [map_measureReal_apply (by fun_prop) measurableSet_Iic]
      congr 1; ext x; simp
    rw [this, hm]
  have h1 : μ.real (Set.Iic 0) + μ.real (Set.Ioi 0) = 1 := by
    rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic]; simp
  have h2 : μ.real (Set.Ici 0) = μ.real (Set.Ioi 0) := by
    rw [← Set.Ioi_insert, Set.insert_eq, measureReal_union (by simp) measurableSet_Ioi]
    have : μ.real {(0:ℝ)} = 0 := by rw [measureReal_def, measure_singleton]; simp
    rw [this, zero_add]
  rw [cdf_real]; linarith

lemma tail_le_pdf_div (t : ℝ) (ht : 0 < t) : 1 - gaussCDF t ≤ gaussPDF t / t := by
  set c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  set h : ℝ → ℝ := fun x => c * Real.exp (-x ^ 2 / 2) with hh
  have hg : gaussianPDFReal 0 1 = h := by
    funext x; rw [gaussianPDFReal_def]; simp [hh, hc]
  have hderiv : ∀ x ∈ Set.Ioi t, HasDerivAt (fun x => -h x) (x * h x) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-x) x := by
      have := ((hasDerivAt_pow 2 x).neg).div_const 2
      exact this.congr_deriv (by simp; ring)
    have h2 := (h1.exp.const_mul c).neg
    exact h2.congr_deriv (by simp only [hh]; ring)
  have hint1 : MeasureTheory.Integrable (fun x : ℝ => x * h x) := by
    have := (integrable_mul_exp_neg_mul_sq (b := (1/2 : ℝ)) (by norm_num)).const_mul c
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [hh]; rw [show -x ^ 2 / 2 = -(1/2:ℝ) * x ^ 2 by ring]; ring
  have hlim : Filter.Tendsto (fun x => -h x) Filter.atTop (nhds 0) := by
    have h3 : Filter.Tendsto (fun x : ℝ => -x ^ 2 / 2) Filter.atTop Filter.atBot := by
      have := (Filter.tendsto_pow_atTop (two_ne_zero)).atTop_div_const (by norm_num : (0:ℝ) < 2)
      have := Filter.tendsto_neg_atTop_atBot.comp this
      refine this.congr fun x => ?_
      show -(x ^ 2 / 2) = -x ^ 2 / 2
      ring
    have := (Real.tendsto_exp_atBot.comp h3).const_mul c
    simp only [mul_zero] at this
    have := this.neg
    simpa [hh] using this
  have hcont : ContinuousWithinAt (fun x => -h x) (Set.Ici t) t := by
    apply Continuous.continuousWithinAt
    simp only [hh]; fun_prop
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint1.integrableOn hlim
  have hI' : ∫ x in Set.Ioi t, x * h x = h t := by rw [hI]; ring
  have hhint : MeasureTheory.Integrable h := by
    rw [← hg]; exact integrable_gaussianPDFReal 0 1
  have htail : 1 - gaussCDF t = ∫ x in Set.Ioi t, h x := by
    rw [tail_real, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero, hg,
      ENNReal.toReal_ofReal]
    exact MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun x _ => by
      simp only [hh]; positivity
  have hmono : ∫ x in Set.Ioi t, h x ≤ ∫ x in Set.Ioi t, t⁻¹ * (x * h x) := by
    apply MeasureTheory.setIntegral_mono_on hhint.integrableOn
      (hint1.integrableOn.const_mul _) measurableSet_Ioi
    intro x hx
    have hx' : t < x := hx
    have hhx : 0 ≤ h x := by simp only [hh]; positivity
    rw [← mul_assoc]
    have : 1 ≤ t⁻¹ * x := by rw [inv_mul_eq_div, le_div_iff₀ ht]; linarith
    nlinarith
  rw [MeasureTheory.integral_const_mul (t⁻¹), hI'] at hmono
  have hpdf : gaussPDF t = h t := by unfold gaussPDF; rw [hg]
  rw [htail, hpdf, div_eq_inv_mul]; exact hmono

end RBA_kappa

namespace RBA_kappa
open RGGThreshold

/-- Quantile facts. -/
lemma zp_facts (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) :
    0 < zp p ∧ 1 - gaussCDF (zp p) ≤ p ∧ ∀ z, z < zp p → p < 1 - gaussCDF z := by
  set S := {z : ℝ | 1 - p ≤ gaussCDF z} with hS
  have hzS : zp p = sInf S := rfl
  have hne : S.Nonempty := by
    have := (ProbabilityTheory.tendsto_cdf_atTop (gaussianReal 0 1)).eventually
      (eventually_gt_nhds (by linarith : 1 - p < 1))
    obtain ⟨z, hz⟩ := this.exists
    exact ⟨z, le_of_lt hz⟩
  have hpos : ∀ z ∈ S, 0 < z := by
    intro z hz
    by_contra h
    push Not at h
    have : gaussCDF z ≤ gaussCDF 0 := ProbabilityTheory.monotone_cdf _ h
    have h2 : 1 - p ≤ gaussCDF z := hz
    rw [cdf_zero] at this; linarith
  have hbdd : BddBelow S := ⟨0, fun z hz => (hpos z hz).le⟩
  have hnot : ∀ z, z < zp p → gaussCDF z < 1 - p := by
    intro z hz
    by_contra h
    push Not at h
    have := csInf_le hbdd (show z ∈ S from h)
    rw [← hzS] at this; linarith
  have hmem : zp p ∈ S := by
    show 1 - p ≤ gaussCDF (zp p)
    have hrc : ContinuousWithinAt gaussCDF (Set.Ioi (zp p)) (zp p) :=
      ((ProbabilityTheory.cdf (gaussianReal 0 1)).right_continuous (zp p)).mono Set.Ioi_subset_Ici_self
    refine ge_of_tendsto hrc (eventually_nhdsWithin_of_forall fun z hz => ?_)
    have hz' : sInf S < z := by rw [← hzS]; exact hz
    obtain ⟨s, hs, hsz⟩ := exists_lt_of_csInf_lt hne hz'
    have h1 : 1 - p ≤ gaussCDF s := hs
    exact le_trans h1 (ProbabilityTheory.monotone_cdf _ hsz.le)
  refine ⟨hpos _ hmem, ?_, ?_⟩
  · have : 1 - p ≤ gaussCDF (zp p) := hmem; linarith
  · intro z hz; have := hnot z hz; linarith

end RBA_kappa

namespace RBA_kappa
open RGGThreshold

lemma F1 (p z L : ℝ) (hp0 : 0 < p) (hL : L = Real.log (1 / p)) (hL0 : 0 ≤ L)
    (hnot : ∀ z', z' < z → p < 1 - gaussCDF z') : z ≤ 2 * Real.sqrt L := by
  by_contra hcon
  push Not at hcon
  obtain ⟨w, hwd⟩ : ∃ w, w = Real.sqrt (2 * L) := ⟨_, rfl⟩
  have hw : w ≤ 2 * Real.sqrt L := by
    rw [hwd, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
  have hw0 : 0 ≤ w := by rw [hwd]; exact Real.sqrt_nonneg _
  obtain ⟨z', hz'd⟩ : ∃ z', z' = (w + z) / 2 := ⟨_, rfl⟩
  have hz'1 : w < z' := by rw [hz'd]; linarith
  have hz'2 : z' < z := by rw [hz'd]; linarith
  have hz'0 : 0 < z' := by linarith
  have h1 := hnot z' hz'2
  have h2 := (RecGaussColoring.Main.fact_2_3 z' hz'0).2
  rw [phiTail_eq] at h2
  have hw2 : w ^ 2 = 2 * L := by rw [hwd]; exact Real.sq_sqrt (by linarith)
  have h3 : 2 * L < z' ^ 2 := by nlinarith
  have h4 : Real.exp (-z' ^ 2 / 2) < Real.exp (-L) := Real.exp_lt_exp.mpr (by linarith)
  have h5 : Real.exp (-L) = p := by
    rw [hL, Real.log_div one_ne_zero hp0.ne', Real.log_one, zero_sub, neg_neg, Real.exp_log hp0]
  linarith

lemma F2 (c : ℝ) (hc : 0 < c)
    (hB : ∀ u : ℝ, 0 ≤ u → c / (u + 1) * Real.exp (-u ^ 2 / 2) ≤ (gaussianReal 0 1).real (Set.Ioi u))
    (p z a : ℝ) (hp0 : 0 < p) (hz0 : 0 < z) (htail : 1 - gaussCDF z ≤ p)
    (ha_eq : a = Real.exp (-z ^ 2 / 2) / Real.sqrt (2 * Real.pi)) :
    a / p ≤ z + (1 + 2 / (c * Real.sqrt (2 * Real.pi))) := by
  have hπ : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have ha0 : 0 < a := by rw [ha_eq]; positivity
  rcases le_or_gt 1 z with hz1 | hz1
  · have h1 := (RecGaussColoring.Main.fact_2_3 z hz0).1
    rw [phiTail_eq] at h1
    have h2 : z / (1 + z ^ 2) * a ≤ p := by
      rw [ha_eq]; refine le_trans (le_of_eq ?_) (le_trans h1 htail); ring
    have h3 : a / p ≤ (1 + z ^ 2) / z := by
      rw [div_le_div_iff₀ hp0 hz0]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h2
      nlinarith
    have h4 : (1 + z ^ 2) / z ≤ z + 1 := by
      rw [div_le_iff₀ hz0]; nlinarith
    have : 0 ≤ 2 / (c * Real.sqrt (2 * Real.pi)) := by positivity
    linarith
  · have h1 := hB z hz0.le
    rw [← tail_real] at h1
    have h2 : c / (z + 1) * (a * Real.sqrt (2 * Real.pi)) ≤ p := by
      rw [ha_eq]; refine le_trans (le_of_eq ?_) (le_trans h1 htail); field_simp
    have h3 : a / p ≤ (z + 1) / (c * Real.sqrt (2 * Real.pi)) := by
      rw [div_le_div_iff₀ hp0 (by positivity)]
      have : c * (a * Real.sqrt (2 * Real.pi)) ≤ p * (z + 1) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h2; linarith
      nlinarith
    have h4 : (z + 1) / (c * Real.sqrt (2 * Real.pi)) ≤ 2 / (c * Real.sqrt (2 * Real.pi)) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith

lemma F3alg (z : ℝ) (hz2 : 2 ≤ z) : z - 2 ≤ (z - 1 / z ^ 2) * (1 - 1 / z) := by
  have hz0 : 0 < z := by linarith
  rw [show (z - 1 / z ^ 2) * (1 - 1 / z) = z - 1 - 1 / z ^ 2 + 1 / z ^ 3 by field_simp; ring]
  have h1 : 1 ≤ z ^ 2 := one_le_pow₀ (by linarith)
  have : 1 / z ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact h1
  have : 0 ≤ 1 / z ^ 3 := by positivity
  linarith

lemma F3 (p z a : ℝ) (hp0 : 0 < p) (hz0 : 0 < z)
    (hnot : ∀ z', z' < z → p < 1 - gaussCDF z')
    (ha_eq : a = Real.exp (-z ^ 2 / 2) / Real.sqrt (2 * Real.pi)) : z - 2 ≤ a / p := by
  have hπ : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have ha0 : 0 < a := by rw [ha_eq]; positivity
  rcases lt_or_ge z 2 with hz2 | hz2
  · have : 0 ≤ a / p := by positivity
    linarith
  · obtain ⟨z', hz'd⟩ : ∃ z', z' = z - 1 / z ^ 2 := ⟨_, rfl⟩
    have hq : 1 / z ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hq0 : 0 < 1 / z ^ 2 := by positivity
    have hz'0 : 0 < z' := by rw [hz'd]; linarith
    have hz'2 : z' < z := by rw [hz'd]; linarith
    have h1 := hnot z' hz'2
    have h2 := tail_le_pdf_div z' hz'0
    have h3 : p ≤ gaussPDF z' / z' := by linarith
    rw [pdf_eq] at h3
    have hratio : Real.exp (-z' ^ 2 / 2) * (1 - 1 / z) ≤ Real.exp (-z ^ 2 / 2) := by
      have e : -z ^ 2 / 2 = -z' ^ 2 / 2 + (-(1 / z) + 1 / (2 * z ^ 4)) := by
        rw [hz'd]; field_simp; ring
      rw [e, Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      have := Real.add_one_le_exp (-(1 / z) + 1 / (2 * z ^ 4))
      have : 0 ≤ 1 / (2 * z ^ 4) := by positivity
      linarith
    have hz1 : 0 ≤ 1 - 1 / z := by
      have : 1 / z ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    have h4 : z' * (1 - 1 / z) ≤ a / p := by
      rw [le_div_iff₀ hp0, ha_eq]
      calc z' * (1 - 1 / z) * p ≤ z' * (1 - 1 / z) *
            (Real.exp (-z' ^ 2 / 2) / Real.sqrt (2 * Real.pi) / z') :=
            mul_le_mul_of_nonneg_left h3 (mul_nonneg hz'0.le hz1)
        _ = Real.exp (-z' ^ 2 / 2) * (1 - 1 / z) / Real.sqrt (2 * Real.pi) := by
            field_simp
        _ ≤ Real.exp (-z ^ 2 / 2) / Real.sqrt (2 * Real.pi) :=
            div_le_div_of_nonneg_right hratio hπ.le
    have h5 := F3alg z hz2
    rw [← hz'd] at h5
    linarith

/-- Final algebra. -/
lemma final (p ρ z w s L K K2 : ℝ) (hp0 : 0 < p) (hρ0 : 0 ≤ ρ) (hw1 : 0 ≤ w) (hw2 : w ≤ 3 / 2)
    (hpw : p * w ≤ 1 / 2) (hs1 : 1 ≤ s) (hsL : s ≤ L) (hs2 : s ^ 2 = L) (hL0 : 0 ≤ L)
    (hpL : p * L ≤ 1) (hK0 : 0 < K) (hρK : ρ ≤ K * s) (hρu : ρ ≤ z + K2) (hρl : z - 2 ≤ ρ)
    (hK2 : 0 ≤ K2) :
    |ρ ^ 3 * w ^ 3| ≤ (K ^ 3 * (27 / 8)) * L ^ (3 / 2 : ℝ) ∧
    |ρ ^ 4 * w ^ 4 - 2 * (ρ ^ 6 * p) * w ^ 5| ≤
      (K ^ 4 * (81 / 16) + 2 * K ^ 6 * (243 / 32)) * L ^ 2 ∧
    |ρ ^ 5 * w ^ 5 * (z - ρ + ρ * (p * w))| ≤
      (K ^ 5 * (243 / 32) * (K2 + 2 + 3 / 2 * K)) * L ^ (5 / 2 : ℝ) := by
  have hρs : ∀ k : ℕ, ρ ^ k ≤ K ^ k * s ^ k := fun k => by
    rw [← mul_pow]; exact pow_le_pow_left₀ hρ0 hρK k
  have hwk : ∀ k : ℕ, w ^ k ≤ (3 / 2) ^ k := fun k => pow_le_pow_left₀ hw1 hw2 k
  have hs0 : 0 ≤ s := by linarith
  have hs32 : s ^ 3 = L ^ (3 / 2 : ℝ) := by
    rw [← hs2, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hs0]; norm_num
  have hs52 : s ^ 5 = L ^ (5 / 2 : ℝ) := by
    rw [← hs2, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hs0]; norm_num
  have hs4 : s ^ 4 = L ^ 2 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]
  have hρp : ρ ^ 2 * p ≤ K ^ 2 := by
    have h1 : ρ ^ 2 * p ≤ (K * s) ^ 2 * p :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ0 hρK 2) hp0.le
    have h2 : (K * s) ^ 2 * p = K ^ 2 * (p * L) := by rw [mul_pow, hs2]; ring
    have h3 : K ^ 2 * (p * L) ≤ K ^ 2 := by
      have := mul_le_mul_of_nonneg_left hpL (sq_nonneg K); linarith
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_nonneg (by positivity)]
    have h := mul_le_mul (hρs 3) (hwk 3) (by positivity) (by positivity)
    rw [hs32] at h
    calc ρ ^ 3 * w ^ 3 ≤ K ^ 3 * L ^ (3 / 2 : ℝ) * (3 / 2) ^ 3 := h
      _ = _ := by ring
  · have h6 : ρ ^ 6 * p ≤ K ^ 4 * s ^ 4 * K ^ 2 := by
      have : ρ ^ 6 * p = ρ ^ 4 * (ρ ^ 2 * p) := by ring
      rw [this]; exact mul_le_mul (hρs 4) hρp (by positivity) (by positivity)
    have hA1 : ρ ^ 4 * w ^ 4 ≤ K ^ 4 * s ^ 4 * (3 / 2) ^ 4 :=
      mul_le_mul (hρs 4) (hwk 4) (by positivity) (by positivity)
    have hA2 : ρ ^ 6 * p * w ^ 5 ≤ K ^ 4 * s ^ 4 * K ^ 2 * (3 / 2) ^ 5 :=
      mul_le_mul h6 (hwk 5) (by positivity) (by positivity)
    rw [hs4] at hA1 hA2
    have hn1 : 0 ≤ ρ ^ 4 * w ^ 4 := by positivity
    have hn2 : 0 ≤ ρ ^ 6 * p * w ^ 5 := by positivity
    have e : 2 * (ρ ^ 6 * p) * w ^ 5 = 2 * (ρ ^ 6 * p * w ^ 5) := by ring
    rw [e, abs_le]
    constructor
    · nlinarith
    · nlinarith
  · have hzr : |z - ρ + ρ * (p * w)| ≤ K2 + 2 + 3 / 2 * K := by
      have hρp1 : ρ * p ≤ K := by
        have h1 : ρ * p ≤ K * s * p := mul_le_mul_of_nonneg_right hρK hp0.le
        have h2 : s * p ≤ 1 := by
          have : s * p ≤ L * p := mul_le_mul_of_nonneg_right hsL hp0.le
          linarith
        have h3 : K * s * p ≤ K := by
          have := mul_le_mul_of_nonneg_left h2 hK0.le; linarith
        linarith
      have h1 : ρ * (p * w) ≤ 3 / 2 * K := by
        have : ρ * (p * w) = (ρ * p) * w := by ring
        rw [this]
        have hρp0 : 0 ≤ ρ * p := by positivity
        calc ρ * p * w ≤ K * (3 / 2) := mul_le_mul hρp1 hw2 hw1 hK0.le
          _ = 3 / 2 * K := by ring
      have h0 : 0 ≤ ρ * (p * w) := by positivity
      rw [abs_le]; constructor <;> linarith
    rw [abs_mul]
    have hA : |ρ ^ 5 * w ^ 5| ≤ K ^ 5 * s ^ 5 * (3 / 2) ^ 5 := by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul (hρs 5) (hwk 5) (by positivity) (by positivity)
    rw [hs52] at hA
    have h := mul_le_mul hA hzr (abs_nonneg _) (by positivity)
    calc |ρ ^ 5 * w ^ 5| * |z - ρ + ρ * (p * w)| ≤
        K ^ 5 * L ^ (5 / 2 : ℝ) * (3 / 2) ^ 5 * (K2 + 2 + 3 / 2 * K) := h
      _ = _ := by ring

end RBA_kappa

open RBA_kappa RGGThreshold in
theorem solution : ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ, 0 < p → p ≤ 1 / 3 →
    |RGGThreshold.kappaTri p| ≤ C * Real.log (1 / p) ^ (3 / 2 : ℝ) ∧
    |RGGThreshold.kappaC4 p| ≤ C * Real.log (1 / p) ^ 2 ∧
    |RGGThreshold.kappaDia p| ≤ C * Real.log (1 / p) ^ (5 / 2 : ℝ) := by
  obtain ⟨c, hc, hB⟩ := BanditAlgorithm.standardGaussian_mills_lower_bound
  obtain ⟨K2, hK2d⟩ : ∃ K2 : ℝ, K2 = 1 + 2 / (c * Real.sqrt (2 * Real.pi)) := ⟨_, rfl⟩
  have hK2' : 1 ≤ K2 := by
    have : 0 ≤ 2 / (c * Real.sqrt (2 * Real.pi)) := by positivity
    rw [hK2d]; linarith
  obtain ⟨K, hKd⟩ : ∃ K : ℝ, K = 2 + K2 := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hKd]; linarith
  obtain ⟨C1, hC1⟩ : ∃ C1 : ℝ, C1 = K ^ 3 * (27 / 8) := ⟨_, rfl⟩
  obtain ⟨C2, hC2⟩ : ∃ C2 : ℝ, C2 = K ^ 4 * (81 / 16) + 2 * K ^ 6 * (243 / 32) := ⟨_, rfl⟩
  obtain ⟨C3, hC3⟩ : ∃ C3 : ℝ, C3 = K ^ 5 * (243 / 32) * (K2 + 2 + 3 / 2 * K) := ⟨_, rfl⟩
  have hC10 : 0 ≤ C1 := by rw [hC1]; positivity
  have hC20 : 0 ≤ C2 := by rw [hC2]; positivity
  have hC30 : 0 ≤ C3 := by rw [hC3]; have : 0 ≤ K2 := by linarith
                           positivity
  refine ⟨C1 + C2 + C3 + 1, by linarith, ?_⟩
  intro p hp0 hp1
  obtain ⟨hz0, htail, hnot⟩ := zp_facts p hp0 hp1
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log (1 / p) := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by
    have h3 : (3 : ℝ) ≤ 1 / p := by rw [le_div_iff₀ hp0]; linarith
    have h4 : Real.log 3 ≤ L := by rw [hL]; exact Real.log_le_log (by norm_num) h3
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have : 1 < Real.log 3 := by rw [Real.lt_log_iff_exp_lt (by norm_num)]; exact he
    linarith
  have hL0 : 0 ≤ L := by linarith
  have hpL : p * L ≤ 1 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 / p by positivity)
    have h2 : L ≤ 1 / p := by rw [hL]; linarith
    rw [le_div_iff₀ hp0] at h2; linarith
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt L := ⟨_, rfl⟩
  have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.mpr hL1
  have hs2 : s ^ 2 = L := by rw [hs]; exact Real.sq_sqrt hL0
  have hsL : s ≤ L := by nlinarith
  have hzs : zp p ≤ 2 * s := by rw [hs]; exact F1 p (zp p) L hp0 hL hL0 hnot
  have ha_eq : aCoef p = Real.exp (-(zp p) ^ 2 / 2) / Real.sqrt (2 * Real.pi) := by
    unfold aCoef; rw [pdf_eq]
  have hρu := F2 c hc hB p (zp p) (aCoef p) hp0 hz0 htail ha_eq
  rw [← hK2d] at hρu
  have hρl := F3 p (zp p) (aCoef p) hp0 hz0 hnot ha_eq
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = aCoef p / p := ⟨_, rfl⟩
  rw [← hρ] at hρu hρl
  have ha0 : 0 < aCoef p := by rw [ha_eq]; positivity
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have haρ : aCoef p = ρ * p := by rw [hρ]; field_simp
  have hρK : ρ ≤ K * s := by
    rw [hKd]; nlinarith
  obtain ⟨w, hw⟩ : ∃ w, w = 1 / (1 - p) := ⟨_, rfl⟩
  have hw0 : 0 < 1 - p := by linarith
  have hw1 : 0 ≤ w := by rw [hw]; positivity
  have hw2 : w ≤ 3 / 2 := by rw [hw, div_le_iff₀ hw0]; linarith
  have hpw : p * w ≤ 1 / 2 := by rw [hw, mul_one_div, div_le_iff₀ hw0]; linarith
  have hT : kappaTri p = ρ ^ 3 * w ^ 3 := by
    unfold kappaTri; rw [haρ, hw]; field_simp
  have hC : kappaC4 p = ρ ^ 4 * w ^ 4 - 2 * (ρ ^ 6 * p) * w ^ 5 := by
    unfold kappaC4; rw [haρ, hw]; field_simp
  have hD : kappaDia p = ρ ^ 5 * w ^ 5 * (zp p - ρ + ρ * (p * w)) := by
    unfold kappaDia; rw [haρ, hw]; field_simp; ring
  obtain ⟨f1, f2, f3⟩ := final p ρ (zp p) w s L K K2 hp0 hρ0 hw1 hw2 hpw hs1 hsL hs2 hL0 hpL hK0
    hρK hρu hρl (by linarith)
  rw [← hC1] at f1; rw [← hC2] at f2; rw [← hC3] at f3
  rw [← hL, hT, hC, hD]
  have hL32 : 0 ≤ L ^ (3 / 2 : ℝ) := Real.rpow_nonneg hL0 _
  have hL52 : 0 ≤ L ^ (5 / 2 : ℝ) := Real.rpow_nonneg hL0 _
  have hL2 : 0 ≤ L ^ 2 := sq_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans f1 (mul_le_mul_of_nonneg_right ?_ hL32); linarith
  · refine le_trans f2 (mul_le_mul_of_nonneg_right ?_ hL2); linarith
  · refine le_trans f3 (mul_le_mul_of_nonneg_right ?_ hL52); linarith
