-- Prove2me | solution 1 for LostSalesConstantOrder.LargeLeadTime.theorem_11
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-01T11:13:45.652345+00:00
-- url     : https://prove2.me/submissions/624bdec0-83e9-43c8-abf2-eec2736ef3da

import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open MeasureTheory ProbabilityTheory Filter Topology Metric
open scoped ENNReal NNReal BigOperators

section SteinHelpers

private noncomputable def stdPhi (t : ℝ) : ℝ :=
  gaussianPDFReal 0 1 t

private lemma stdPhi_eq (t : ℝ) :
    stdPhi t = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) := by
  dsimp [stdPhi]
  rw [gaussianPDFReal_def]
  simp

private lemma stdPhi_symm (t : ℝ) : stdPhi (-t) = stdPhi t := by
  simp [stdPhi_eq]

private lemma stdPhi_pos (t : ℝ) : 0 < stdPhi t :=
  gaussianPDFReal_pos 0 1 t one_ne_zero

private lemma stdPhi_nonneg (t : ℝ) : 0 ≤ stdPhi t :=
  (stdPhi_pos t).le

private lemma stdPhi_cont : Continuous stdPhi := by
  have : stdPhi = fun t => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) :=
    funext stdPhi_eq
  rw [this]
  fun_prop

private lemma stdPhi_integrable : Integrable stdPhi volume :=
  integrable_gaussianPDFReal 0 1

private lemma stdPhi_integral_one : ∫ t : ℝ, stdPhi t = 1 :=
  integral_gaussianPDFReal_eq_one 0 one_ne_zero

private lemma hasDerivAt_stdPhi (t : ℝ) : HasDerivAt stdPhi (-t * stdPhi t) t := by
  have h1 : HasDerivAt (fun s : ℝ => -s ^ 2 / 2) (-t) t :=
    ((hasDerivAt_pow 2 t).neg.div_const 2).congr_deriv (by ring)
  have h2 := (h1.exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  have hfn : (fun s => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-s ^ 2 / 2)) = stdPhi :=
    funext fun s => (stdPhi_eq s).symm
  rw [hfn] at h2
  exact h2.congr_deriv (by rw [stdPhi_eq]; ring)

private lemma stdPhi_pow_tendsto_atTop (k : ℕ) :
    Tendsto (fun t : ℝ => |t| ^ k * stdPhi t) atTop (𝓝 0) := by
  let C : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * ((k + 1).factorial : ℝ) * (2 : ℝ) ^ (k + 1)
  have hbound : ∀ᶠ t : ℝ in atTop, ‖|t| ^ k * stdPhi t‖ ≤ C / t ^ (k + 2) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := by linarith
    have hnonneg : 0 ≤ t ^ 2 / 2 := by positivity
    have hexp := Real.pow_div_factorial_le_exp (t ^ 2 / 2) hnonneg (k + 1)
    have hpos_p : 0 < (t ^ 2 / 2) ^ (k + 1) / ((k + 1).factorial : ℝ) := by positivity
    have hinv := one_div_le_one_div_of_le hpos_p hexp
    have hexp_neg : Real.exp (-t ^ 2 / 2) = 1 / Real.exp (t ^ 2 / 2) := by
      rw [show -t ^ 2 / 2 = -(t ^ 2 / 2) by ring, Real.exp_neg, one_div]
    have hinv2 : 1 / ((t ^ 2 / 2) ^ (k + 1) / ((k + 1).factorial : ℝ)) =
        ((k + 1).factorial : ℝ) * (2 : ℝ) ^ (k + 1) / t ^ (2 * (k + 1)) := by
      rw [div_pow, one_div_div, ← pow_mul]
      field_simp
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (stdPhi_nonneg _)),
      abs_of_pos ht0, stdPhi_eq, hexp_neg]
    have hmul : t ^ k * ((Real.sqrt (2 * Real.pi))⁻¹ * (1 / Real.exp (t ^ 2 / 2))) ≤
        t ^ k * ((Real.sqrt (2 * Real.pi))⁻¹ *
          (((k + 1).factorial : ℝ) * (2 : ℝ) ^ (k + 1) / t ^ (2 * (k + 1)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hinv.trans_eq hinv2) (by positivity))
        (pow_nonneg ht0.le k)
    refine hmul.trans_eq ?_
    have hpow : t ^ (2 * (k + 1)) = t ^ k * t ^ (k + 2) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    have htk : t ^ k ≠ 0 := pow_ne_zero _ ht0.ne'
    have htk2 : t ^ (k + 2) ≠ 0 := pow_ne_zero _ ht0.ne'
    dsimp [C]
    field_simp
  have hlim : Tendsto (fun t : ℝ => C / t ^ (k + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (Nat.succ_ne_zero _))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun t => mul_nonneg (pow_nonneg (abs_nonneg _) _) (stdPhi_nonneg _))
    (by
      filter_upwards [hbound] with t ht
      rwa [← Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (stdPhi_nonneg _))])

private lemma stdPhi_tendsto_atBot : Tendsto stdPhi atBot (𝓝 0) := by
  have h0 := (stdPhi_pow_tendsto_atTop 0).comp tendsto_neg_atBot_atTop
  refine h0.congr' (Eventually.of_forall fun t => ?_)
  simp [stdPhi_symm]

private lemma stdPhi_pow_tendsto_atBot (k : ℕ) :
    Tendsto (fun t : ℝ => |t| ^ k * stdPhi t) atBot (𝓝 0) := by
  have h0 := (stdPhi_pow_tendsto_atTop k).comp tendsto_neg_atBot_atTop
  refine h0.congr' (Eventually.of_forall fun t => ?_)
  simp [stdPhi_symm]

private noncomputable def stdCdf (w : ℝ) : ℝ :=
  ∫ t in Set.Iic w, stdPhi t

private noncomputable def stdTail (w : ℝ) : ℝ :=
  ∫ t in Set.Ici w, stdPhi t

private lemma stdTail_eq_stdCdf_neg (w : ℝ) : stdTail w = stdCdf (-w) := by
  dsimp [stdTail, stdCdf]
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding stdPhi (Set.Iic (-w))
  have hpre : (fun x : ℝ => -x) ⁻¹' Set.Iic (-w) = Set.Ici w := by
    ext x; simp
  rw [hpre] at h
  have hfun : (fun x => stdPhi (-x)) = stdPhi := funext stdPhi_symm
  change ∫ x in Set.Ici w, (fun y => stdPhi (-y)) x ∂volume = ∫ y in Set.Iic (-w), stdPhi y ∂volume at h
  rw [hfun] at h
  exact h

private lemma stdCdf_add_stdTail (w : ℝ) : stdCdf w + stdTail w = 1 := by
  dsimp [stdCdf, stdTail]
  rw [integral_Ici_eq_integral_Ioi,
    intervalIntegral.integral_Iic_add_Ioi stdPhi_integrable.integrableOn stdPhi_integrable.integrableOn]
  exact stdPhi_integral_one

private lemma stdCdf_nonneg (w : ℝ) : 0 ≤ stdCdf w :=
  setIntegral_nonneg measurableSet_Iic fun _ _ => stdPhi_nonneg _

private lemma stdTail_nonneg (w : ℝ) : 0 ≤ stdTail w :=
  setIntegral_nonneg measurableSet_Ici fun _ _ => stdPhi_nonneg _

private lemma stdCdf_pos (w : ℝ) : 0 < stdCdf w := by
  have hcomp : IsCompact (Set.Icc (w - 1) w) := isCompact_Icc
  have hne : (Set.Icc (w - 1) w).Nonempty := ⟨w, by linarith, le_rfl⟩
  obtain ⟨x₀, _, hx₀⟩ := hcomp.exists_isMinOn hne stdPhi_cont.continuousOn
  have hpos : 0 < stdPhi x₀ := stdPhi_pos x₀
  have hle1 : stdPhi x₀ ≤ ∫ t in Set.Ioc (w - 1) w, stdPhi t := by
    have hconst : (∫ _ in Set.Ioc (w - 1) w, stdPhi x₀) = stdPhi x₀ := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]
      ring
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (C := stdPhi x₀) measure_Ioc_lt_top.ne)
      stdPhi_integrable.integrableOn measurableSet_Ioc fun t ht => hx₀ ⟨ht.1.le, ht.2⟩
  have hle2 : ∫ t in Set.Ioc (w - 1) w, stdPhi t ≤ stdCdf w :=
    setIntegral_mono_set stdPhi_integrable.integrableOn
      (Eventually.of_forall stdPhi_nonneg) (Set.Ioc_subset_Iic_self.eventuallyLE)
  linarith

private lemma stdTail_pos (w : ℝ) : 0 < stdTail w := by
  rw [stdTail_eq_stdCdf_neg]
  exact stdCdf_pos (-w)

private lemma hasDerivAt_stdCdf (w : ℝ) : HasDerivAt stdCdf (stdPhi w) w := by
  have hdiff : ∀ x : ℝ, stdCdf x = stdCdf 0 + ∫ t in (0 : ℝ)..x, stdPhi t := fun x => by
    dsimp [stdCdf]
    rw [← intervalIntegral.integral_Iic_sub_Iic stdPhi_integrable.integrableOn stdPhi_integrable.integrableOn]
    ring
  have hint : IntervalIntegrable stdPhi volume 0 w := stdPhi_integrable.intervalIntegrable
  have hd := intervalIntegral.integral_hasDerivAt_right hint
    (stdPhi_cont.stronglyMeasurableAtFilter _ _) stdPhi_cont.continuousAt
  have hc := hd.const_add (stdCdf 0)
  have hfun : (fun x => stdCdf 0 + ∫ t in (0 : ℝ)..x, stdPhi t) = stdCdf :=
    funext fun x => (hdiff x).symm
  rw [hfun] at hc
  exact hc

private lemma hasDerivAt_stdTail (w : ℝ) : HasDerivAt stdTail (-stdPhi w) w := by
  have h1 := (hasDerivAt_stdCdf (-w)).comp w (hasDerivAt_neg w)
  have hfun : (fun x => stdCdf (-x)) = stdTail := funext fun x => (stdTail_eq_stdCdf_neg x).symm
  change HasDerivAt (fun x => stdCdf (-x)) (stdPhi (-w) * -1) w at h1
  rw [hfun, stdPhi_symm] at h1
  exact h1.congr_deriv (by ring)

private lemma stdPhi_poly_integrable (k : ℕ) :
    Integrable (fun t : ℝ => |t| ^ k * stdPhi t) volume := by
  let A : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  let C₂ : ℝ := A * ((k + 1).factorial : ℝ) * (2 : ℝ) ^ (k + 1)
  let C : ℝ := max (2 * A) (2 * C₂)
  have hbound : ∀ t : ℝ, ‖|t| ^ k * stdPhi t‖ ≤ C * (1 + t ^ 2)⁻¹ := by
    intro t
    have hnonneg : 0 ≤ |t| ^ k * stdPhi t := mul_nonneg (pow_nonneg (abs_nonneg _) _) (stdPhi_nonneg _)
    rw [Real.norm_of_nonneg hnonneg]
    have hA_nonneg : 0 ≤ A := by positivity
    by_cases ht : |t| ≤ 1
    · have hpow : |t| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
      have hexp : Real.exp (-t ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
      have hphi : stdPhi t ≤ A := by
        rw [stdPhi_eq]
        exact mul_le_of_le_one_right hA_nonneg hexp
      have hprod : |t| ^ k * stdPhi t ≤ 1 * A :=
        mul_le_mul hpow hphi (stdPhi_nonneg t) zero_le_one
      have hsq1 : t ^ 2 ≤ 1 := by
        have := sq_abs t
        nlinarith [abs_nonneg t]
      have hinv : (1 : ℝ) ≤ 2 * (1 + t ^ 2)⁻¹ := by
        have hpos : 0 < 1 + t ^ 2 := by positivity
        rw [← div_eq_mul_inv, one_le_div hpos]
        linarith
      calc |t| ^ k * stdPhi t ≤ A := by linarith
        _ = A * 1 := (mul_one A).symm
        _ ≤ A * (2 * (1 + t ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hinv hA_nonneg
        _ = (2 * A) * (1 + t ^ 2)⁻¹ := by ring
        _ ≤ C * (1 + t ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · push Not at ht
      have ht2_pos : 0 < t ^ 2 := by
        have ha : 0 < |t| := by linarith
        simpa [sq_abs] using sq_pos_of_pos ha
      have hexp := Real.pow_div_factorial_le_exp (t ^ 2 / 2) (by positivity) (k + 1)
      have hpos_p : 0 < (t ^ 2 / 2) ^ (k + 1) / ((k + 1).factorial : ℝ) := by positivity
      have hinv := one_div_le_one_div_of_le hpos_p hexp
      have hexp_neg : Real.exp (-t ^ 2 / 2) = 1 / Real.exp (t ^ 2 / 2) := by
        rw [show -t ^ 2 / 2 = -(t ^ 2 / 2) by ring, Real.exp_neg, one_div]
      have hinv2 : 1 / ((t ^ 2 / 2) ^ (k + 1) / ((k + 1).factorial : ℝ)) =
          ((k + 1).factorial : ℝ) * (2 : ℝ) ^ (k + 1) / |t| ^ (2 * (k + 1)) := by
        rw [div_pow, one_div_div, ← sq_abs t, ← pow_mul]
        field_simp
      have hA_nonneg : 0 ≤ A := by positivity
      have hmul : |t| ^ k * stdPhi t ≤ C₂ / |t| ^ (k + 2) := by
        rw [stdPhi_eq, hexp_neg]
        have h1 : |t| ^ k * (A * (1 / Real.exp (t ^ 2 / 2))) ≤
            |t| ^ k * (A * (((k + 1).factorial : ℝ) * (2 : ℝ) ^ (k + 1) / |t| ^ (2 * (k + 1)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hinv.trans_eq hinv2) hA_nonneg)
            (pow_nonneg (abs_nonneg t) k)
        refine h1.trans_eq ?_
        have hpow : |t| ^ (2 * (k + 1)) = |t| ^ k * |t| ^ (k + 2) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]
        have htk : |t| ^ k ≠ 0 := pow_ne_zero _ (by linarith)
        have htk2 : |t| ^ (k + 2) ≠ 0 := pow_ne_zero _ (by linarith)
        dsimp [C₂]
        field_simp
      have hpow_ge : t ^ 2 ≤ |t| ^ (k + 2) := by
        rw [← sq_abs, pow_add]
        have htk : 1 ≤ |t| ^ k := one_le_pow₀ ht.le
        nlinarith [sq_nonneg |t|]
      have ht2_pos : 0 < t ^ 2 := by
        have ha : 0 < |t| := by linarith
        simpa [sq_abs] using sq_pos_of_pos ha
      have hC2_nonneg : 0 ≤ C₂ := by positivity
      have hdiv_le : C₂ / |t| ^ (k + 2) ≤ C₂ / t ^ 2 :=
        div_le_div_of_nonneg_left hC2_nonneg ht2_pos hpow_ge
      have hinv_t2 : (1 : ℝ) / t ^ 2 ≤ 2 * (1 + t ^ 2)⁻¹ := by
        have h1t2 : 0 < 1 + t ^ 2 := by positivity
        have h1lt : 1 < t ^ 2 := by rw [← sq_abs]; nlinarith
        rw [← div_eq_mul_inv, div_le_div_iff₀ ht2_pos h1t2]
        linarith
      calc |t| ^ k * stdPhi t ≤ C₂ / |t| ^ (k + 2) := hmul
        _ ≤ C₂ / t ^ 2 := hdiv_le
        _ = C₂ * (1 / t ^ 2) := by ring
        _ ≤ C₂ * (2 * (1 + t ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hinv_t2 hC2_nonneg
        _ = (2 * C₂) * (1 + t ^ 2)⁻¹ := by ring
        _ ≤ C * (1 + t ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hcont : Continuous (fun t : ℝ => |t| ^ k * stdPhi t) :=
    ((continuous_abs.pow k).mul stdPhi_cont)
  exact (integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall hbound)

private lemma stdPhi_mul_id_integrable : Integrable (fun t : ℝ => t * stdPhi t) volume := by
  have h1 := stdPhi_poly_integrable 1
  refine h1.mono' (continuous_id.mul stdPhi_cont).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdPhi_nonneg t), pow_one]

private lemma stdPhi_abs_mul_integral : ∫ t : ℝ, |t| * stdPhi t = 2 * stdPhi 0 := by
  have hint : Integrable (fun t : ℝ => |t| * stdPhi t) volume := by
    simpa using stdPhi_poly_integrable 1
  rw [← intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn]
  have hneg : ∫ t in Set.Iic (0 : ℝ), |t| * stdPhi t = stdPhi 0 := by
    have hcongr : Set.EqOn (fun t : ℝ => |t| * stdPhi t) (fun t => -t * stdPhi t) (Set.Iic 0) := by
      intro t ht
      dsimp only
      rw [abs_of_nonpos (Set.mem_Iic.mp ht)]
    rw [setIntegral_congr_fun measurableSet_Iic hcongr]
    have hi : IntegrableOn (fun t : ℝ => -t * stdPhi t) (Set.Iic 0) volume := by
      simpa [neg_mul] using (stdPhi_mul_id_integrable.neg.integrableOn (s := Set.Iic (0 : ℝ)))
    simpa [neg_mul] using integral_Iic_of_hasDerivAt_of_tendsto'
      (fun t _ => hasDerivAt_stdPhi t) hi stdPhi_tendsto_atBot
  have hpos : ∫ t in Set.Ioi (0 : ℝ), |t| * stdPhi t = stdPhi 0 := by
    have hcongr : Set.EqOn (fun t : ℝ => |t| * stdPhi t) (fun t => t * stdPhi t) (Set.Ioi 0) := by
      intro t ht
      dsimp only
      rw [abs_of_pos (Set.mem_Ioi.mp ht)]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt (fun s => -stdPhi s) (t * stdPhi t) t := fun t _ =>
      (hasDerivAt_stdPhi t).neg.congr_deriv (by ring)
    have hi : IntegrableOn (fun t : ℝ => t * stdPhi t) (Set.Ioi 0) volume :=
      stdPhi_mul_id_integrable.integrableOn
    have htend : Tendsto (fun t => -stdPhi t) atTop (𝓝 0) := by
      have h0 := stdPhi_pow_tendsto_atTop 0
      simp only [pow_zero, one_mul] at h0
      simpa using h0.neg
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hi htend]
    simp
  rw [hneg, hpos]
  ring

private lemma two_mul_stdPhi_zero_le_one : 2 * stdPhi 0 ≤ 1 := by
  rw [stdPhi_eq]
  simp only [neg_zero, zero_pow two_ne_zero, zero_div, Real.exp_zero, mul_one]
  have hpi : 2 < Real.pi := by linarith [Real.pi_gt_three]
  have hsq : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)).symm.le.trans (Real.sqrt_le_sqrt (by linarith))
  have hpos : 0 < Real.sqrt (2 * Real.pi) := by positivity
  rw [← div_eq_mul_inv, div_le_one hpos]
  exact hsq

private lemma stdCdf_le_stdPhi_of_le_neg_one {a : ℝ} (ha : a ≤ -1) : stdCdf a ≤ stdPhi a := by
  dsimp [stdCdf]
  have hi : IntegrableOn (fun t : ℝ => -t * stdPhi t) (Set.Iic a) volume := by
    simpa [neg_mul] using (stdPhi_mul_id_integrable.neg.integrableOn (s := Set.Iic a))
  have hmono : ∫ t in Set.Iic a, stdPhi t ≤ ∫ t in Set.Iic a, (-t) * stdPhi t := by
    refine setIntegral_mono_on stdPhi_integrable.integrableOn hi measurableSet_Iic fun t ht => ?_
    have htle : 1 ≤ -t := by linarith [Set.mem_Iic.mp ht]
    calc stdPhi t = 1 * stdPhi t := (one_mul _).symm
      _ ≤ (-t) * stdPhi t := mul_le_mul_of_nonneg_right htle (stdPhi_nonneg t)
  have heq : ∫ t in Set.Iic a, (-t) * stdPhi t = stdPhi a := by
    simpa [neg_mul] using
      integral_Iic_of_hasDerivAt_of_tendsto' (fun t _ => hasDerivAt_stdPhi t) hi stdPhi_tendsto_atBot
  linarith

private lemma stdTail_le_stdPhi_of_one_le {b : ℝ} (hb : 1 ≤ b) : stdTail b ≤ stdPhi b := by
  rw [stdTail_eq_stdCdf_neg, ← stdPhi_symm b]
  exact stdCdf_le_stdPhi_of_le_neg_one (by linarith)

private lemma stdCdf_mul_pow_tendsto_atBot (k : ℕ) :
    Tendsto (fun t : ℝ => |t| ^ k * stdCdf t) atBot (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (stdPhi_pow_tendsto_atBot k)
    (Eventually.of_forall fun t => mul_nonneg (pow_nonneg (abs_nonneg _) _) (stdCdf_nonneg _)) ?_
  filter_upwards [eventually_le_atBot (-1 : ℝ)] with t ht
  exact mul_le_mul_of_nonneg_left (stdCdf_le_stdPhi_of_le_neg_one ht) (pow_nonneg (abs_nonneg _) _)

private lemma stdTail_mul_pow_tendsto_atTop (k : ℕ) :
    Tendsto (fun t : ℝ => |t| ^ k * stdTail t) atTop (𝓝 0) := by
  have h0 := (stdCdf_mul_pow_tendsto_atBot k).comp tendsto_neg_atTop_atBot
  refine h0.congr' (Eventually.of_forall fun t => ?_)
  simp [stdTail_eq_stdCdf_neg]

private lemma integrableOn_stdCdf_Iic (w : ℝ) : IntegrableOn stdCdf (Set.Iic w) volume := by
  let F : ℝ → ℝ := fun t => t * stdCdf t + stdPhi t
  have hF_deriv : ∀ t, HasDerivAt F (stdCdf t) t := fun t => by
    have h1 := (hasDerivAt_id t).mul (hasDerivAt_stdCdf t)
    have h2 := h1.add (hasDerivAt_stdPhi t)
    exact h2.congr_deriv (by simp only [id_eq]; ring)
  have hcont_cdf : Continuous stdCdf :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_stdCdf t).differentiableAt.continuousAt
  have hint : ∀ a : ℝ, ∫ t in a..w, stdCdf t = F w - F a := fun a =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF_deriv t)
      (hcont_cdf.intervalIntegrable _ _)
  have hF_bot : Tendsto F atBot (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => -(|t| ^ 1 * stdCdf t) + stdPhi t) atBot (𝓝 0) := by
      have := (stdCdf_mul_pow_tendsto_atBot 1).neg.add stdPhi_tendsto_atBot
      simpa using this
    refine h0.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    dsimp [F]
    rw [pow_one, abs_of_nonpos ht]
    ring
  have hbd : ∃ M : ℝ, ∀ a : ℝ, a ≤ w → ∫ t in a..w, ‖stdCdf t‖ ≤ M := by
    obtain ⟨B, hB⟩ := (hF_bot.eventually (Metric.ball_mem_nhds 0 one_pos)).exists_forall_of_atBot
    have hcontF : Continuous F := continuous_iff_continuousAt.mpr fun t => (hF_deriv t).continuousAt
    obtain ⟨m₀, _, hm₀⟩ := (isCompact_Icc (a := min B w) (b := w)).exists_isMinOn
      ⟨w, by simp, le_rfl⟩ hcontF.continuousOn
    refine ⟨F w - min (F m₀) (-1), fun a haw => ?_⟩
    have hnorm : (fun t => ‖stdCdf t‖) = stdCdf := funext fun t => Real.norm_of_nonneg (stdCdf_nonneg t)
    rw [hnorm, hint a]
    by_cases haB : a ≤ B
    · have hFa : |F a| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hB a haB
      linarith [abs_lt.mp hFa, min_le_right (F m₀) (-1)]
    · push Not at haB
      have ha_mem : a ∈ Set.Icc (min B w) w := ⟨by linarith [min_le_left B w], haw⟩
      have hle : F m₀ ≤ F a := hm₀ ha_mem
      linarith [min_le_left (F m₀) (-1)]
  obtain ⟨M, hM⟩ := hbd
  exact integrableOn_Iic_of_intervalIntegral_norm_bounded M w
    (fun a => hcont_cdf.integrableOn_Ioc)
    tendsto_id (eventually_le_atBot w |>.mono fun a ha => hM a ha)

private lemma integral_stdCdf_Iic (w : ℝ) : ∫ t in Set.Iic w, stdCdf t = w * stdCdf w + stdPhi w := by
  let F : ℝ → ℝ := fun t => t * stdCdf t + stdPhi t
  have hF_deriv : ∀ t ∈ Set.Iic w, HasDerivAt F (stdCdf t) t := fun t _ => by
    have h1 := (hasDerivAt_id t).mul (hasDerivAt_stdCdf t)
    have h2 := h1.add (hasDerivAt_stdPhi t)
    exact h2.congr_deriv (by simp only [id_eq]; ring)
  have hF_bot : Tendsto F atBot (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => -(|t| ^ 1 * stdCdf t) + stdPhi t) atBot (𝓝 0) := by
      have := (stdCdf_mul_pow_tendsto_atBot 1).neg.add stdPhi_tendsto_atBot
      simpa using this
    refine h0.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    dsimp [F]; rw [pow_one, abs_of_nonpos ht]; ring
  simpa [F] using integral_Iic_of_hasDerivAt_of_tendsto' hF_deriv (integrableOn_stdCdf_Iic w) hF_bot

private lemma integrableOn_stdTail_Ici (w : ℝ) : IntegrableOn stdTail (Set.Ici w) volume := by
  have heq : stdTail = fun t => stdCdf (-t) := funext stdTail_eq_stdCdf_neg
  rw [heq]
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Set.Iic (-w)) (f := stdCdf)
  have hpre : (fun t : ℝ => -t) ⁻¹' Set.Iic (-w) = Set.Ici w := by ext t; simp
  rw [hpre] at h
  exact h.mpr (integrableOn_stdCdf_Iic (-w))

private lemma integral_stdTail_Ici (w : ℝ) : ∫ t in Set.Ici w, stdTail t = stdPhi w - w * stdTail w := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding stdCdf (Set.Iic (-w))
  have hpre : (fun t : ℝ => -t) ⁻¹' Set.Iic (-w) = Set.Ici w := by ext t; simp
  rw [hpre] at h
  have hfun : (fun t => stdCdf (-t)) = stdTail := funext fun t => (stdTail_eq_stdCdf_neg t).symm
  change ∫ t in Set.Ici w, (fun s => stdCdf (-s)) t ∂volume = ∫ t in Set.Iic (-w), stdCdf t ∂volume at h
  rw [hfun, integral_stdCdf_Iic] at h
  rw [h, stdPhi_symm, ← stdTail_eq_stdCdf_neg]
  ring

private lemma mills_lower_bound (w : ℝ) : 0 ≤ (1 + w ^ 2) * stdTail w - w * stdPhi w := by
  let ψ : ℝ → ℝ := fun t => stdTail t - t / (1 + t ^ 2) * stdPhi t
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (-2 / (1 + t ^ 2) ^ 2 * stdPhi t) t := fun t => by
    have hpos : 1 + t ^ 2 ≠ 0 := by positivity
    have hq : HasDerivAt (fun s : ℝ => s / (1 + s ^ 2)) ((1 - t ^ 2) / (1 + t ^ 2) ^ 2) t := by
      have hd := (hasDerivAt_id t).div ((hasDerivAt_pow 2 t).const_add 1) hpos
      exact hd.congr_deriv (by simp only [id_eq]; ring)
    have hm := hq.mul (hasDerivAt_stdPhi t)
    have ht := (hasDerivAt_stdTail t).sub hm
    exact ht.congr_deriv (by field_simp; ring)
  have hψ_anti : Antitone ψ := by
    refine antitone_of_deriv_nonpos (fun t => (hψ_deriv t).differentiableAt) fun t => ?_
    rw [(hψ_deriv t).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
      (stdPhi_nonneg t)
  have hψ_lim : Tendsto ψ atTop (𝓝 0) := by
    have ht1 : Tendsto stdTail atTop (𝓝 0) := by
      have := stdTail_mul_pow_tendsto_atTop 0
      simpa using this
    have ht2 : Tendsto (fun t : ℝ => t / (1 + t ^ 2) * stdPhi t) atTop (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ => |t| ^ 1 * stdPhi t) atTop (𝓝 0) := stdPhi_pow_tendsto_atTop 1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h0.neg) h0 ?_ ?_
      all_goals
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        have h1 : t / (1 + t ^ 2) ≤ t := by
          rw [div_le_iff₀ (by positivity : 0 < 1 + t ^ 2)]
          nlinarith [sq_nonneg t]
        have h2 : 0 ≤ t / (1 + t ^ 2) := div_nonneg ht (by positivity)
        have ha : |t| = t := abs_of_nonneg ht
        simp only [pow_one, ha]
        first
        | (rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (by linarith) (stdPhi_nonneg t))
        | exact mul_le_mul_of_nonneg_right h1 (stdPhi_nonneg t)
    simpa [ψ] using ht1.sub ht2
  have hψ_nonneg : 0 ≤ ψ w := by
    by_contra hneg
    push Not at hneg
    obtain ⟨b, hb_lim, hb_ge⟩ := ((hψ_lim.eventually (Ioi_mem_nhds hneg)).and
      (eventually_ge_atTop w)).exists
    have hanti := hψ_anti hb_ge
    linarith
  have h1w : 0 < 1 + w ^ 2 := by positivity
  have hmul := mul_nonneg h1w.le hψ_nonneg
  dsimp [ψ] at hmul
  have heq : (1 + w ^ 2) * (stdTail w - w / (1 + w ^ 2) * stdPhi w) =
      (1 + w ^ 2) * stdTail w - w * stdPhi w := by
    field_simp [h1w.ne']
  linarith

private lemma mills_lower_bound_neg (w : ℝ) : 0 ≤ (1 + w ^ 2) * stdCdf w + w * stdPhi w := by
  have h := mills_lower_bound (-w)
  rw [neg_sq, stdTail_eq_stdCdf_neg, neg_neg, stdPhi_symm] at h
  linarith

private lemma LipschitzWith.abs_le_add_const {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (x : ℝ) :
    |f x| ≤ |f 0| + |x| := by
  have h1 : dist (f x) (f 0) ≤ (1 : ℝ≥0) * dist x 0 := hf.dist_le_mul x 0
  simp only [Real.dist_eq, sub_zero, NNReal.coe_one, one_mul] at h1
  calc |f x| = |(f x - f 0) + f 0| := by ring_nf
    _ ≤ |f x - f 0| + |f 0| := abs_add_le _ _
    _ ≤ |f 0| + |x| := by linarith

private lemma smooth_lip_bound {h h' : ℝ → ℝ}
    (hh_deriv : ∀ t, HasDerivAt h (h' t) t) (hh'_bd : ∀ t, |h' t| ≤ 1) (x y : ℝ) :
    |h y - h x| ≤ |y - x| := by
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hh_deriv t).hasDerivWithinAt)
    (fun t _ => by simpa [Real.norm_eq_abs] using hh'_bd t)
    convex_univ (Set.mem_univ x) (Set.mem_univ y)
  simpa [Real.norm_eq_abs] using hmv

private lemma integral_h_mul_stdPhi_integrable {h : ℝ → ℝ} (hcont : Continuous h)
    (hbd : ∃ C : ℝ, ∀ t, |h t| ≤ C + |t|) :
    Integrable (fun t : ℝ => h t * stdPhi t) volume := by
  obtain ⟨C, hC⟩ := hbd
  have hdom : Integrable (fun t : ℝ => |C| * stdPhi t + |t| * stdPhi t) volume :=
    (stdPhi_integrable.const_mul |C|).add (by simpa using stdPhi_poly_integrable 1)
  refine hdom.mono' (hcont.mul stdPhi_cont).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdPhi_nonneg t)]
  have h1 : |h t| ≤ |C| + |t| := (hC t).trans (add_le_add (le_abs_self C) le_rfl)
  nlinarith [stdPhi_nonneg t]

private lemma prod_stdCdf_tendsto_atBot {h : ℝ → ℝ} (hbd : ∃ C : ℝ, ∀ t, |h t| ≤ C + |t|) :
    Tendsto (fun t : ℝ => h t * stdCdf t) atBot (𝓝 0) := by
  obtain ⟨C, hC⟩ := hbd
  have hdom : Tendsto (fun t : ℝ => |C| * stdCdf t + |t| ^ 1 * stdCdf t) atBot (𝓝 0) := by
    have h0 := (stdCdf_mul_pow_tendsto_atBot 0).const_mul |C|
    simp only [pow_zero, one_mul, mul_zero] at h0
    simpa using h0.add (stdCdf_mul_pow_tendsto_atBot 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hdom.neg) hdom ?_ ?_
  all_goals
    filter_upwards with t
    have h1 : |h t| ≤ |C| + |t| := (hC t).trans (add_le_add (le_abs_self C) le_rfl)
    have h2 : |h t * stdCdf t| ≤ |C| * stdCdf t + |t| ^ 1 * stdCdf t := by
      rw [abs_mul, abs_of_nonneg (stdCdf_nonneg t), pow_one]
      nlinarith [stdCdf_nonneg t]
    linarith [(abs_le.mp h2).1, (abs_le.mp h2).2]

private lemma prod_stdTail_tendsto_atTop {h : ℝ → ℝ} (hbd : ∃ C : ℝ, ∀ t, |h t| ≤ C + |t|) :
    Tendsto (fun t : ℝ => h t * stdTail t) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hbd
  have hdom : Tendsto (fun t : ℝ => |C| * stdTail t + |t| ^ 1 * stdTail t) atTop (𝓝 0) := by
    have h0 := (stdTail_mul_pow_tendsto_atTop 0).const_mul |C|
    simp only [pow_zero, one_mul, mul_zero] at h0
    simpa using h0.add (stdTail_mul_pow_tendsto_atTop 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hdom.neg) hdom ?_ ?_
  all_goals
    filter_upwards with t
    have h1 : |h t| ≤ |C| + |t| := (hC t).trans (add_le_add (le_abs_self C) le_rfl)
    have h2 : |h t * stdTail t| ≤ |C| * stdTail t + |t| ^ 1 * stdTail t := by
      rw [abs_mul, abs_of_nonneg (stdTail_nonneg t), pow_one]
      nlinarith [stdTail_nonneg t]
    linarith [(abs_le.mp h2).1, (abs_le.mp h2).2]

private noncomputable def steinF (h : ℝ → ℝ) (w : ℝ) : ℝ :=
  (stdPhi w)⁻¹ * ∫ t in Set.Iic w, h t * stdPhi t

private noncomputable def steinF' (h : ℝ → ℝ) (w : ℝ) : ℝ :=
  w * steinF h w + h w

private lemma hasDerivAt_steinF {h : ℝ → ℝ} (hcont : Continuous h)
    (hbd : ∃ C : ℝ, ∀ t, |h t| ≤ C + |t|) (w : ℝ) :
    HasDerivAt (steinF h) (steinF' h w) w := by
  have hint : Integrable (fun t : ℝ => h t * stdPhi t) volume :=
    integral_h_mul_stdPhi_integrable hcont hbd
  let I : ℝ → ℝ := fun x => ∫ t in Set.Iic x, h t * stdPhi t
  have hI_diff : ∀ x : ℝ, I x = I 0 + ∫ t in (0 : ℝ)..x, h t * stdPhi t := fun x => by
    dsimp [I]
    rw [← intervalIntegral.integral_Iic_sub_Iic hint.integrableOn hint.integrableOn]
    ring
  have hI_deriv : HasDerivAt I (h w * stdPhi w) w := by
    have hint_iv : IntervalIntegrable (fun t : ℝ => h t * stdPhi t) volume 0 w :=
      hint.intervalIntegrable
    have hd := intervalIntegral.integral_hasDerivAt_right hint_iv
      ((hcont.mul stdPhi_cont).stronglyMeasurableAtFilter _ _) (hcont.mul stdPhi_cont).continuousAt
    have hc := hd.const_add (I 0)
    have hfun : (fun x => I 0 + ∫ t in (0 : ℝ)..x, h t * stdPhi t) = I := funext fun x => (hI_diff x).symm
    rw [hfun] at hc
    exact hc
  have hinv : HasDerivAt (fun x => (stdPhi x)⁻¹) (-(-w * stdPhi w / stdPhi w ^ 2)) w :=
    ((hasDerivAt_stdPhi w).fun_inv (stdPhi_pos w).ne').congr_deriv (by ring)
  have hmul := hinv.mul hI_deriv
  change HasDerivAt (steinF h) (steinF' h w) w
  refine hmul.congr_deriv ?_
  dsimp [steinF', steinF, I]
  have hpw := (stdPhi_pos w).ne'
  field_simp

private lemma steinF_ibp_eq {h h' : ℝ → ℝ} (hh_deriv : ∀ t, HasDerivAt h (h' t) t)
    (hh'_cont : Continuous h') (hh'_bd : ∀ t, |h' t| ≤ 1)
    (hh_mean : ∫ t : ℝ, h t * stdPhi t = 0) (w : ℝ) :
    steinF h w =
      -(stdTail w / stdPhi w) * (∫ t in Set.Iic w, h' t * stdCdf t) -
      (stdCdf w / stdPhi w) * (∫ t in Set.Ici w, h' t * stdTail t) := by
  have hbd : ∃ C : ℝ, ∀ t, |h t| ≤ C + |t| := ⟨|h 0|, fun t => by
    have h1 := smooth_lip_bound hh_deriv hh'_bd 0 t
    rw [sub_zero] at h1
    calc |h t| = |(h t - h 0) + h 0| := by ring_nf
      _ ≤ |h t - h 0| + |h 0| := abs_add_le _ _
      _ ≤ |h 0| + |t| := by linarith⟩
  have hcont : Continuous h := continuous_iff_continuousAt.mpr fun t => (hh_deriv t).continuousAt
  have hint_all : Integrable (fun t => h t * stdPhi t) volume :=
    integral_h_mul_stdPhi_integrable hcont hbd
  have hc_int_Iic : IntegrableOn (fun t => h' t * stdCdf t) (Set.Iic w) volume := by
    refine (integrableOn_stdCdf_Iic w).mono'
      ((hh'_cont.mul (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_stdCdf t).differentiableAt.continuousAt)).aestronglyMeasurable.restrict)
      (ae_restrict_of_forall_mem measurableSet_Iic fun t _ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdCdf_nonneg t)]
    exact mul_le_of_le_one_left (stdCdf_nonneg t) (hh'_bd t)
  have hc_int_Ici : IntegrableOn (fun t => h' t * stdTail t) (Set.Ici w) volume := by
    refine (integrableOn_stdTail_Ici w).mono'
      ((hh'_cont.mul (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_stdTail t).differentiableAt.continuousAt)).aestronglyMeasurable.restrict)
      (ae_restrict_of_forall_mem measurableSet_Ici fun t _ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdTail_nonneg t)]
    exact mul_le_of_le_one_left (stdTail_nonneg t) (hh'_bd t)
  have hibp_left : ∫ t in Set.Iic w, h t * stdPhi t =
      h w * stdCdf w - ∫ t in Set.Iic w, h' t * stdCdf t := by
    have hc_prod : Continuous (fun t => h t * stdCdf t) :=
      hcont.mul (continuous_iff_continuousAt.mpr fun t =>
        (hasDerivAt_stdCdf t).differentiableAt.continuousAt)
    have hzero : Tendsto (fun t => h t * stdCdf t) (nhdsWithin w (Set.Iio w)) (𝓝 (h w * stdCdf w)) :=
      hc_prod.continuousWithinAt.tendsto
    have hbot : Tendsto (fun t => h t * stdCdf t) atBot (𝓝 0) := prod_stdCdf_tendsto_atBot hbd
    have h1 := integral_Iic_mul_deriv_eq_deriv_mul (fun t _ => hh_deriv t)
      (fun t _ => hasDerivAt_stdCdf t) hint_all.integrableOn hc_int_Iic hzero hbot
    simpa using h1
  have hibp_right : ∫ t in Set.Ici w, h t * stdPhi t =
      h w * stdTail w + ∫ t in Set.Ici w, h' t * stdTail t := by
    rw [integral_Ici_eq_integral_Ioi]
    have hc_prod : Continuous (fun t => h t * (-stdTail t)) :=
      hcont.mul (continuous_iff_continuousAt.mpr fun t =>
        (hasDerivAt_stdTail t).differentiableAt.continuousAt).neg
    have hzero : Tendsto (fun t => h t * (-stdTail t)) (nhdsWithin w (Set.Ioi w))
        (𝓝 (h w * (-stdTail w))) := hc_prod.continuousWithinAt.tendsto
    have htop : Tendsto (fun t => h t * (-stdTail t)) atTop (𝓝 0) := by
      simpa [mul_neg] using (prod_stdTail_tendsto_atTop hbd).neg
    have hv : ∀ t ∈ Set.Ioi w, HasDerivAt (fun s => -stdTail s) (stdPhi t) t := fun t _ =>
      (hasDerivAt_stdTail t).neg.congr_deriv (by ring)
    have hc_neg : IntegrableOn (fun t => h' t * (-stdTail t)) (Set.Ioi w) volume := by
      have h0 := (hc_int_Ici.mono_set Set.Ioi_subset_Ici_self).neg
      convert h0 using 1
      ext t; simp [mul_neg]
    have h1 := integral_Ioi_mul_deriv_eq_deriv_mul (fun t _ => hh_deriv t) hv hint_all.integrableOn
      hc_neg hzero htop
    have heq_int : ∫ t in Set.Ioi w, h' t * (-stdTail t) = -∫ t in Set.Ici w, h' t * stdTail t := by
      simp_rw [mul_neg, integral_neg, integral_Ici_eq_integral_Ioi]
    rw [heq_int] at h1
    linarith
  have hsplit : (∫ t in Set.Iic w, h t * stdPhi t) + ∫ t in Set.Ici w, h t * stdPhi t = 0 := by
    rw [integral_Ici_eq_integral_Ioi,
      intervalIntegral.integral_Iic_add_Ioi hint_all.integrableOn hint_all.integrableOn, hh_mean]
  have hhw : h w = (∫ t in Set.Iic w, h' t * stdCdf t) - ∫ t in Set.Ici w, h' t * stdTail t := by
    have hsum1 := stdCdf_add_stdTail w
    have hmul : h w * (stdCdf w + stdTail w) =
        (∫ t in Set.Iic w, h' t * stdCdf t) - ∫ t in Set.Ici w, h' t * stdTail t := by
      linarith [hibp_left, hibp_right, hsplit]
    rwa [hsum1, mul_one] at hmul
  have hIic : ∫ t in Set.Iic w, h t * stdPhi t =
      -stdTail w * (∫ t in Set.Iic w, h' t * stdCdf t) -
        stdCdf w * (∫ t in Set.Ici w, h' t * stdTail t) := by
    have hsum1 := stdCdf_add_stdTail w
    calc ∫ t in Set.Iic w, h t * stdPhi t
        = h w * stdCdf w - ∫ t in Set.Iic w, h' t * stdCdf t := hibp_left
      _ = ((∫ t in Set.Iic w, h' t * stdCdf t) - ∫ t in Set.Ici w, h' t * stdTail t) * stdCdf w -
            ∫ t in Set.Iic w, h' t * stdCdf t := by rw [hhw]
      _ = -stdTail w * (∫ t in Set.Iic w, h' t * stdCdf t) -
            stdCdf w * (∫ t in Set.Ici w, h' t * stdTail t) := by
          rw [show stdCdf w = 1 - stdTail w by linarith]
          ring
  dsimp [steinF]
  rw [hIic]
  have hpw := (stdPhi_pos w).ne'
  field_simp

private lemma abs_steinF_le_one {h h' : ℝ → ℝ} (hh_deriv : ∀ t, HasDerivAt h (h' t) t)
    (hh'_cont : Continuous h') (hh'_bd : ∀ t, |h' t| ≤ 1)
    (hh_mean : ∫ t : ℝ, h t * stdPhi t = 0) (w : ℝ) :
    |steinF h w| ≤ 1 := by
  rw [steinF_ibp_eq hh_deriv hh'_cont hh'_bd hh_mean w]
  have hc_int_Iic : IntegrableOn (fun t => h' t * stdCdf t) (Set.Iic w) volume := by
    refine (integrableOn_stdCdf_Iic w).mono'
      ((hh'_cont.mul (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_stdCdf t).differentiableAt.continuousAt)).aestronglyMeasurable.restrict)
      (ae_restrict_of_forall_mem measurableSet_Iic fun t _ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdCdf_nonneg t)]
    exact mul_le_of_le_one_left (stdCdf_nonneg t) (hh'_bd t)
  have hc_int_Ici : IntegrableOn (fun t => h' t * stdTail t) (Set.Ici w) volume := by
    refine (integrableOn_stdTail_Ici w).mono'
      ((hh'_cont.mul (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_stdTail t).differentiableAt.continuousAt)).aestronglyMeasurable.restrict)
      (ae_restrict_of_forall_mem measurableSet_Ici fun t _ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdTail_nonneg t)]
    exact mul_le_of_le_one_left (stdTail_nonneg t) (hh'_bd t)
  have hleft_bd : |∫ t in Set.Iic w, h' t * stdCdf t| ≤ w * stdCdf w + stdPhi w := by
    calc |∫ t in Set.Iic w, h' t * stdCdf t|
        = ‖∫ t in Set.Iic w, h' t * stdCdf t‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in Set.Iic w, ‖h' t * stdCdf t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Iic w, stdCdf t := by
        refine setIntegral_mono_on hc_int_Iic.norm (integrableOn_stdCdf_Iic w) measurableSet_Iic fun t _ => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdCdf_nonneg t)]
        exact mul_le_of_le_one_left (stdCdf_nonneg t) (hh'_bd t)
      _ = w * stdCdf w + stdPhi w := integral_stdCdf_Iic w
  have hright_bd : |∫ t in Set.Ici w, h' t * stdTail t| ≤ stdPhi w - w * stdTail w := by
    calc |∫ t in Set.Ici w, h' t * stdTail t|
        = ‖∫ t in Set.Ici w, h' t * stdTail t‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in Set.Ici w, ‖h' t * stdTail t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ici w, stdTail t := by
        refine setIntegral_mono_on hc_int_Ici.norm (integrableOn_stdTail_Ici w) measurableSet_Ici fun t _ => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdTail_nonneg t)]
        exact mul_le_of_le_one_left (stdTail_nonneg t) (hh'_bd t)
      _ = stdPhi w - w * stdTail w := integral_stdTail_Ici w
  have hq1 : 0 ≤ stdTail w / stdPhi w := div_nonneg (stdTail_nonneg w) (stdPhi_nonneg w)
  have hq2 : 0 ≤ stdCdf w / stdPhi w := div_nonneg (stdCdf_nonneg w) (stdPhi_nonneg w)
  calc |-(stdTail w / stdPhi w) * (∫ t in Set.Iic w, h' t * stdCdf t) -
          (stdCdf w / stdPhi w) * (∫ t in Set.Ici w, h' t * stdTail t)|
      ≤ |-(stdTail w / stdPhi w) * (∫ t in Set.Iic w, h' t * stdCdf t)| +
          |(stdCdf w / stdPhi w) * (∫ t in Set.Ici w, h' t * stdTail t)| := abs_sub _ _
    _ = (stdTail w / stdPhi w) * |∫ t in Set.Iic w, h' t * stdCdf t| +
          (stdCdf w / stdPhi w) * |∫ t in Set.Ici w, h' t * stdTail t| := by
        rw [abs_mul, abs_neg, abs_of_nonneg hq1, abs_mul, abs_of_nonneg hq2]
    _ ≤ (stdTail w / stdPhi w) * (w * stdCdf w + stdPhi w) +
          (stdCdf w / stdPhi w) * (stdPhi w - w * stdTail w) := by gcongr
    _ = stdTail w + stdCdf w := by
        have hpw := (stdPhi_pos w).ne'
        field_simp
        ring
    _ = 1 := by linarith [stdCdf_add_stdTail w]

private noncomputable def steinF'' (h' : ℝ → ℝ) (w : ℝ) : ℝ :=
  h' w -
    ((1 + w ^ 2) * stdTail w / stdPhi w - w) * (∫ t in Set.Iic w, h' t * stdCdf t) -
    ((1 + w ^ 2) * stdCdf w / stdPhi w + w) * (∫ t in Set.Ici w, h' t * stdTail t)

private lemma integrableOn_h'_stdCdf {h' : ℝ → ℝ} (hh'_cont : Continuous h')
    (hh'_bd : ∀ t, |h' t| ≤ 1) (a : ℝ) :
    IntegrableOn (fun t => h' t * stdCdf t) (Set.Iic a) volume := by
  refine (integrableOn_stdCdf_Iic a).mono'
    ((hh'_cont.mul (continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_stdCdf t).differentiableAt.continuousAt)).aestronglyMeasurable.restrict)
    (ae_restrict_of_forall_mem measurableSet_Iic fun t _ => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdCdf_nonneg t)]
  exact mul_le_of_le_one_left (stdCdf_nonneg t) (hh'_bd t)

private lemma integrableOn_h'_stdTail {h' : ℝ → ℝ} (hh'_cont : Continuous h')
    (hh'_bd : ∀ t, |h' t| ≤ 1) (a : ℝ) :
    IntegrableOn (fun t => h' t * stdTail t) (Set.Ici a) volume := by
  refine (integrableOn_stdTail_Ici a).mono'
    ((hh'_cont.mul (continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_stdTail t).differentiableAt.continuousAt)).aestronglyMeasurable.restrict)
    (ae_restrict_of_forall_mem measurableSet_Ici fun t _ => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdTail_nonneg t)]
  exact mul_le_of_le_one_left (stdTail_nonneg t) (hh'_bd t)

private lemma hasDerivAt_integral_h'_stdCdf {h' : ℝ → ℝ} (hh'_cont : Continuous h')
    (hh'_bd : ∀ t, |h' t| ≤ 1) (w : ℝ) :
    HasDerivAt (fun x => ∫ t in Set.Iic x, h' t * stdCdf t) (h' w * stdCdf w) w := by
  let f : ℝ → ℝ := fun t => h' t * stdCdf t
  have hf_cont : Continuous f := hh'_cont.mul
    (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_stdCdf t).differentiableAt.continuousAt)
  have hf_int : IntegrableOn f (Set.Iic (w + 1)) volume := integrableOn_h'_stdCdf hh'_cont hh'_bd (w + 1)
  have hev : (fun x => (∫ t in Set.Iic (w - 1), f t) + ∫ t in (w - 1)..x, f t) =ᶠ[𝓝 w]
      fun x => ∫ t in Set.Iic x, f t := by
    filter_upwards [Icc_mem_nhds (by linarith : w - 1 < w) (by linarith : w < w + 1)] with x hx
    have hx1 : IntegrableOn f (Set.Iic x) volume := hf_int.mono_set (Set.Iic_subset_Iic.mpr hx.2)
    have hw1 : IntegrableOn f (Set.Iic (w - 1)) volume :=
      hf_int.mono_set (Set.Iic_subset_Iic.mpr (by linarith))
    rw [← intervalIntegral.integral_Iic_sub_Iic hw1 hx1]
    ring
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hf_cont.intervalIntegrable (w - 1) w) (hf_cont.stronglyMeasurableAtFilter _ _) hf_cont.continuousAt
  exact ((hd.const_add _).congr_of_eventuallyEq hev.symm).congr_deriv (by simp [f])

private lemma hasDerivAt_integral_h'_stdTail {h' : ℝ → ℝ} (hh'_cont : Continuous h')
    (hh'_bd : ∀ t, |h' t| ≤ 1) (w : ℝ) :
    HasDerivAt (fun x => ∫ t in Set.Ici x, h' t * stdTail t) (-(h' w * stdTail w)) w := by
  let f : ℝ → ℝ := fun t => h' t * stdTail t
  have hf_cont : Continuous f := hh'_cont.mul
    (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_stdTail t).differentiableAt.continuousAt)
  have hf_int : IntegrableOn f (Set.Ici (w - 1)) volume := integrableOn_h'_stdTail hh'_cont hh'_bd (w - 1)
  have hev : (fun x => (∫ t in Set.Ici (w - 1), f t) - ∫ t in (w - 1)..x, f t) =ᶠ[𝓝 w]
      fun x => ∫ t in Set.Ici x, f t := by
    filter_upwards [Icc_mem_nhds (by linarith : w - 1 < w) (by linarith : w < w + 1)] with x hx
    rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
    have hf' : IntegrableOn f (Set.Ioi (w - 1)) volume := hf_int.mono_set Set.Ioi_subset_Ici_self
    rw [← intervalIntegral.integral_Ioi_sub_Ioi hf' hx.1]
    ring
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hf_cont.intervalIntegrable (w - 1) w) (hf_cont.stronglyMeasurableAtFilter _ _) hf_cont.continuousAt
  exact (((hasDerivAt_const w _).sub hd).congr_of_eventuallyEq hev.symm).congr_deriv (by simp [f])

private lemma hasDerivAt_stdTail_div_stdPhi (w : ℝ) :
    HasDerivAt (fun x => stdTail x / stdPhi x) (w * stdTail w / stdPhi w - 1) w := by
  have hd := (hasDerivAt_stdTail w).div (hasDerivAt_stdPhi w) (stdPhi_pos w).ne'
  refine hd.congr_deriv ?_
  have hpw := (stdPhi_pos w).ne'
  field_simp
  ring

private lemma hasDerivAt_stdCdf_div_stdPhi (w : ℝ) :
    HasDerivAt (fun x => stdCdf x / stdPhi x) (1 + w * stdCdf w / stdPhi w) w := by
  have hd := (hasDerivAt_stdCdf w).div (hasDerivAt_stdPhi w) (stdPhi_pos w).ne'
  refine hd.congr_deriv ?_
  have hpw := (stdPhi_pos w).ne'
  field_simp
  ring

private lemma steinF'_eq {h h' : ℝ → ℝ} (hh_deriv : ∀ t, HasDerivAt h (h' t) t)
    (hh'_cont : Continuous h') (hh'_bd : ∀ t, |h' t| ≤ 1)
    (hh_mean : ∫ t : ℝ, h t * stdPhi t = 0) (w : ℝ) :
    steinF' h w =
      (1 - w * stdTail w / stdPhi w) * (∫ t in Set.Iic w, h' t * stdCdf t) -
      (1 + w * stdCdf w / stdPhi w) * (∫ t in Set.Ici w, h' t * stdTail t) := by
  have hbd : ∃ C : ℝ, ∀ t, |h t| ≤ C + |t| := ⟨|h 0|, fun t => by
    have h1 := smooth_lip_bound hh_deriv hh'_bd 0 t
    rw [sub_zero] at h1
    calc |h t| = |(h t - h 0) + h 0| := by rw [sub_add_cancel]
      _ ≤ |h t - h 0| + |h 0| := abs_add_le _ _
      _ ≤ |h 0| + |t| := by linarith⟩
  have hcont : Continuous h := continuous_iff_continuousAt.mpr fun t => (hh_deriv t).continuousAt
  have hd1 : HasDerivAt (steinF h) (steinF' h w) w := hasDerivAt_steinF hcont hbd w
  have hdL := hasDerivAt_integral_h'_stdCdf hh'_cont hh'_bd w
  have hdR := hasDerivAt_integral_h'_stdTail hh'_cont hh'_bd w
  have h1 := (hasDerivAt_stdTail_div_stdPhi w).neg.mul hdL
  have h2 := (hasDerivAt_stdCdf_div_stdPhi w).mul hdR
  have hdiff := h1.sub h2
  have hfun : (fun x => -(stdTail x / stdPhi x) * (∫ t in Set.Iic x, h' t * stdCdf t) -
      (stdCdf x / stdPhi x) * (∫ t in Set.Ici x, h' t * stdTail t)) = steinF h := by
    ext x
    exact (steinF_ibp_eq hh_deriv hh'_cont hh'_bd hh_mean x).symm
  change HasDerivAt (fun x => -(stdTail x / stdPhi x) * (∫ t in Set.Iic x, h' t * stdCdf t) -
      (stdCdf x / stdPhi x) * (∫ t in Set.Ici x, h' t * stdTail t)) _ w at hdiff
  rw [hfun] at hdiff
  have heq := hd1.unique hdiff
  rw [heq]
  have hpw := (stdPhi_pos w).ne'
  simp only [Pi.neg_apply]
  field_simp
  ring

private lemma hasDerivAt_steinF' {h h' : ℝ → ℝ} (hh_deriv : ∀ t, HasDerivAt h (h' t) t)
    (hh'_cont : Continuous h') (hh'_bd : ∀ t, |h' t| ≤ 1)
    (hh_mean : ∫ t : ℝ, h t * stdPhi t = 0) (w : ℝ) :
    HasDerivAt (steinF' h) (steinF'' h' w) w := by
  have hfun : (fun x => (1 - x * stdTail x / stdPhi x) * (∫ t in Set.Iic x, h' t * stdCdf t) -
      (1 + x * stdCdf x / stdPhi x) * (∫ t in Set.Ici x, h' t * stdTail t)) = steinF' h := by
    ext x
    exact (steinF'_eq hh_deriv hh'_cont hh'_bd hh_mean x).symm
  have hc1 : HasDerivAt (fun x => 1 - x * (stdTail x / stdPhi x))
      (-((1 + w ^ 2) * stdTail w / stdPhi w - w)) w := by
    have hm := (hasDerivAt_id w).mul (hasDerivAt_stdTail_div_stdPhi w)
    refine ((hasDerivAt_const w (1 : ℝ)).sub hm).congr_deriv ?_
    have hpw := (stdPhi_pos w).ne'
    simp only [id_eq]
    field_simp
    ring
  have hc2 : HasDerivAt (fun x => 1 + x * (stdCdf x / stdPhi x))
      ((1 + w ^ 2) * stdCdf w / stdPhi w + w) w := by
    have hm := (hasDerivAt_id w).mul (hasDerivAt_stdCdf_div_stdPhi w)
    refine (hm.const_add (1 : ℝ)).congr_deriv ?_
    have hpw := (stdPhi_pos w).ne'
    simp only [id_eq]
    field_simp
    ring
  have hdL := hasDerivAt_integral_h'_stdCdf hh'_cont hh'_bd w
  have hdR := hasDerivAt_integral_h'_stdTail hh'_cont hh'_bd w
  have htot := (hc1.mul hdL).sub (hc2.mul hdR)
  have heq_f : (fun x => (1 - x * (stdTail x / stdPhi x)) * (∫ t in Set.Iic x, h' t * stdCdf t) -
      (1 + x * (stdCdf x / stdPhi x)) * (∫ t in Set.Ici x, h' t * stdTail t)) = steinF' h := by
    rw [← hfun]
    ext x
    ring
  change HasDerivAt (fun x => (1 - x * (stdTail x / stdPhi x)) * (∫ t in Set.Iic x, h' t * stdCdf t) -
      (1 + x * (stdCdf x / stdPhi x)) * (∫ t in Set.Ici x, h' t * stdTail t)) _ w at htot
  rw [heq_f] at htot
  refine htot.congr_deriv ?_
  dsimp [steinF'']
  have hsum := stdCdf_add_stdTail w
  have hpw := (stdPhi_pos w).ne'
  have htail : stdTail w = 1 - stdCdf w := by linarith
  rw [htail]
  field_simp
  ring

private lemma abs_steinF''_le_two {h' : ℝ → ℝ} (hh'_cont : Continuous h')
    (hh'_bd : ∀ t, |h' t| ≤ 1) (w : ℝ) :
    |steinF'' h' w| ≤ 2 := by
  dsimp [steinF'']
  have hleft_bd : |∫ t in Set.Iic w, h' t * stdCdf t| ≤ w * stdCdf w + stdPhi w := by
    calc |∫ t in Set.Iic w, h' t * stdCdf t|
        = ‖∫ t in Set.Iic w, h' t * stdCdf t‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in Set.Iic w, ‖h' t * stdCdf t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Iic w, stdCdf t := by
        refine setIntegral_mono_on (integrableOn_h'_stdCdf hh'_cont hh'_bd w).norm
          (integrableOn_stdCdf_Iic w) measurableSet_Iic fun t _ => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdCdf_nonneg t)]
        exact mul_le_of_le_one_left (stdCdf_nonneg t) (hh'_bd t)
      _ = w * stdCdf w + stdPhi w := integral_stdCdf_Iic w
  have hright_bd : |∫ t in Set.Ici w, h' t * stdTail t| ≤ stdPhi w - w * stdTail w := by
    calc |∫ t in Set.Ici w, h' t * stdTail t|
        = ‖∫ t in Set.Ici w, h' t * stdTail t‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in Set.Ici w, ‖h' t * stdTail t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ici w, stdTail t := by
        refine setIntegral_mono_on (integrableOn_h'_stdTail hh'_cont hh'_bd w).norm
          (integrableOn_stdTail_Ici w) measurableSet_Ici fun t _ => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdTail_nonneg t)]
        exact mul_le_of_le_one_left (stdTail_nonneg t) (hh'_bd t)
      _ = stdPhi w - w * stdTail w := integral_stdTail_Ici w
  have hg1 : 0 ≤ (1 + w ^ 2) * stdTail w / stdPhi w - w := by
    have h1 := mills_lower_bound w
    rw [sub_nonneg] at h1 ⊢
    rw [le_div_iff₀ (stdPhi_pos w)]
    linarith
  have hg2 : 0 ≤ (1 + w ^ 2) * stdCdf w / stdPhi w + w := by
    have h1 := mills_lower_bound_neg w
    have hpw := (stdPhi_pos w).ne'
    have heq : (1 + w ^ 2) * stdCdf w / stdPhi w + w =
        ((1 + w ^ 2) * stdCdf w + w * stdPhi w) / stdPhi w := by
      field_simp
    rw [heq]
    exact div_nonneg h1 (stdPhi_nonneg w)
  have htri : |h' w - ((1 + w ^ 2) * stdTail w / stdPhi w - w) * (∫ t in Set.Iic w, h' t * stdCdf t) -
      ((1 + w ^ 2) * stdCdf w / stdPhi w + w) * (∫ t in Set.Ici w, h' t * stdTail t)| ≤
      |h' w| + ((1 + w ^ 2) * stdTail w / stdPhi w - w) * |∫ t in Set.Iic w, h' t * stdCdf t| +
        ((1 + w ^ 2) * stdCdf w / stdPhi w + w) * |∫ t in Set.Ici w, h' t * stdTail t| := by
    calc _ ≤ |h' w - ((1 + w ^ 2) * stdTail w / stdPhi w - w) * (∫ t in Set.Iic w, h' t * stdCdf t)| +
          |((1 + w ^ 2) * stdCdf w / stdPhi w + w) * (∫ t in Set.Ici w, h' t * stdTail t)| := abs_sub _ _
      _ ≤ (|h' w| + |((1 + w ^ 2) * stdTail w / stdPhi w - w) * (∫ t in Set.Iic w, h' t * stdCdf t)|) +
          |((1 + w ^ 2) * stdCdf w / stdPhi w + w) * (∫ t in Set.Ici w, h' t * stdTail t)| := by
          gcongr; exact abs_sub _ _
      _ = _ := by rw [abs_mul, abs_of_nonneg hg1, abs_mul, abs_of_nonneg hg2]
  calc _ ≤ |h' w| + ((1 + w ^ 2) * stdTail w / stdPhi w - w) * |∫ t in Set.Iic w, h' t * stdCdf t| +
          ((1 + w ^ 2) * stdCdf w / stdPhi w + w) * |∫ t in Set.Ici w, h' t * stdTail t| := htri
    _ ≤ 1 + ((1 + w ^ 2) * stdTail w / stdPhi w - w) * (w * stdCdf w + stdPhi w) +
          ((1 + w ^ 2) * stdCdf w / stdPhi w + w) * (stdPhi w - w * stdTail w) := by
        gcongr
        exact hh'_bd w
    _ = 1 + (stdTail w + stdCdf w) := by
        have hpw := (stdPhi_pos w).ne'
        field_simp
        ring
    _ = 2 := by linarith [stdCdf_add_stdTail w]

private lemma steinF'_lip {h h' : ℝ → ℝ} (hh_deriv : ∀ t, HasDerivAt h (h' t) t)
    (hh'_cont : Continuous h') (hh'_bd : ∀ t, |h' t| ≤ 1)
    (hh_mean : ∫ t : ℝ, h t * stdPhi t = 0) (a b : ℝ) :
    |steinF' h a - steinF' h b| ≤ 2 * |a - b| := by
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hasDerivAt_steinF' hh_deriv hh'_cont hh'_bd hh_mean t).hasDerivWithinAt)
    (fun t _ => by simpa [Real.norm_eq_abs] using abs_steinF''_le_two hh'_cont hh'_bd t)
    convex_univ (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using hmv

private lemma steinF_taylor_err {h h' : ℝ → ℝ} (hh_deriv : ∀ t, HasDerivAt h (h' t) t)
    (hh'_cont : Continuous h') (hh'_bd : ∀ t, |h' t| ≤ 1)
    (hh_mean : ∫ t : ℝ, h t * stdPhi t = 0) (w d : ℝ) :
    |d * (steinF h (w + d) - steinF h w) - d ^ 2 * steinF' h w| ≤ |d| ^ 3 := by
  have hbd : ∃ C : ℝ, ∀ t, |h t| ≤ C + |t| := ⟨|h 0|, fun t => by
    have h1 := smooth_lip_bound hh_deriv hh'_bd 0 t
    rw [sub_zero] at h1
    calc |h t| = |(h t - h 0) + h 0| := by rw [sub_add_cancel]
      _ ≤ |h t - h 0| + |h 0| := abs_add_le _ _
      _ ≤ |h 0| + |t| := by linarith⟩
  have hcont : Continuous h := continuous_iff_continuousAt.mpr fun t => (hh_deriv t).continuousAt
  let φ : ℝ → ℝ := fun u => steinF h (w + u * d) - u * d * steinF' h w
  let φ' : ℝ → ℝ := fun u => d * (steinF' h (w + u * d) - steinF' h w)
  have hφ_deriv : ∀ u, HasDerivAt φ (φ' u) u := fun u => by
    have harg : HasDerivAt (fun s : ℝ => w + s * d) d u :=
      (((hasDerivAt_id u).mul_const d).const_add w).congr_deriv (by ring)
    have hcomp := (hasDerivAt_steinF hcont hbd (w + u * d)).comp u harg
    have hlin : HasDerivAt (fun s : ℝ => s * d * steinF' h w) (d * steinF' h w) u :=
      (((hasDerivAt_id u).mul_const d).mul_const (steinF' h w)).congr_deriv (by ring)
    exact (hcomp.sub hlin).congr_deriv (by dsimp [φ']; ring)
  have hcont_φ' : Continuous φ' := by
    have hc : Continuous (steinF' h) :=
      continuous_iff_continuousAt.mpr fun t =>
        (hasDerivAt_steinF' hh_deriv hh'_cont hh'_bd hh_mean t).differentiableAt.continuousAt
    exact continuous_const.mul (hc.comp (continuous_const.add (continuous_id.mul continuous_const)) |>.sub continuous_const)
  have hint_φ : ∫ u in (0 : ℝ)..1, φ' u = steinF h (w + d) - steinF h w - d * steinF' h w := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hφ_deriv u)
      (hcont_φ'.intervalIntegrable 0 1)]
    simp [φ]
    ring
  have hbd_int : |∫ u in (0 : ℝ)..1, φ' u| ≤ d ^ 2 := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (a := (0 : ℝ)) (b := 1) (f := φ') (g := fun u => 2 * d ^ 2 * u) zero_le_one
      (Eventually.of_forall fun u hu => by
        rw [Real.norm_eq_abs]
        dsimp [φ']
        rw [abs_mul]
        have hlip := steinF'_lip hh_deriv hh'_cont hh'_bd hh_mean (w + u * d) w
        have hsub : w + u * d - w = u * d := by ring
        rw [hsub, abs_mul, abs_of_nonneg hu.1.le] at hlip
        have h1 : |d| * |steinF' h (w + u * d) - steinF' h w| ≤ |d| * (2 * (u * |d|)) :=
          mul_le_mul_of_nonneg_left hlip (abs_nonneg d)
        calc |d| * |steinF' h (w + u * d) - steinF' h w| ≤ |d| * (2 * (u * |d|)) := h1
          _ = 2 * d ^ 2 * u := by rw [← sq_abs d]; ring)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
    have hid_int : ∫ u in (0 : ℝ)..1, (u : ℝ) = 1 / 2 := by
      have hid_d : ∀ u : ℝ, HasDerivAt (fun x : ℝ => x ^ 2 / 2) u u := fun u =>
        ((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hid_d u)
        (continuous_id.intervalIntegrable 0 1)]
      norm_num
    have hval : ∫ u in (0 : ℝ)..1, (2 * d ^ 2 * u : ℝ) = d ^ 2 := by
      rw [intervalIntegral.integral_const_mul, hid_int]
      ring
    rw [Real.norm_eq_abs, hval] at hle
    exact hle
  rw [hint_φ] at hbd_int
  calc |d * (steinF h (w + d) - steinF h w) - d ^ 2 * steinF' h w|
      = |d * (steinF h (w + d) - steinF h w - d * steinF' h w)| := by congr 1; ring
    _ = |d| * |steinF h (w + d) - steinF h w - d * steinF' h w| := abs_mul _ _
    _ ≤ |d| * d ^ 2 := mul_le_mul_of_nonneg_left hbd_int (abs_nonneg d)
    _ = |d| ^ 3 := by rw [← sq_abs d]; ring

private lemma theorem_11_smooth {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (h3 : Integrable (fun ω => |X 0 ω| ^ 3) μ)
    (hmean : ∫ ω, X 0 ω ∂μ = 0) (hvar : ∫ ω, X 0 ω ^ 2 ∂μ = 1)
    {h h' : ℝ → ℝ} (hh_deriv : ∀ t, HasDerivAt h (h' t) t)
    (hh'_cont : Continuous h') (hh'_bd : ∀ t, |h' t| ≤ 1)
    (hh_mean : ∫ t : ℝ, h t * stdPhi t = 0) (n : ℕ) (hn : 1 ≤ n) :
    |∫ ω, h ((n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ i ∈ Finset.range n, X i ω) ∂μ| ≤
      3 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∫ ω, |X 0 ω| ^ 3 ∂μ := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let c : ℝ := (n : ℝ) ^ (-(1 / 2 : ℝ))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hn_pos _
  have hc_sq : c ^ 2 = (n : ℝ)⁻¹ := by
    dsimp [c]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]
    norm_num
    exact Real.rpow_neg_one _
  have hnc3 : (n : ℝ) * c ^ 3 = c := by
    calc (n : ℝ) * c ^ 3 = (n : ℝ) * c ^ 2 * c := by ring
      _ = (n : ℝ) * (n : ℝ)⁻¹ * c := by rw [hc_sq]
      _ = c := by rw [mul_inv_cancel₀ hn_pos.ne', one_mul]
  have h0_int2 : Integrable (fun ω => X 0 ω ^ 2) μ := by
    refine (h3.const_mul (2 / 3 : ℝ) |>.add (integrable_const (1 / 3 : ℝ))).mono'
      ((hmeas 0).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have ha := abs_nonneg (X 0 ω)
    have hsq := sq_nonneg (|X 0 ω| - 1)
    nlinarith
  have h0_int1 : Integrable (X 0) μ := by
    refine (h0_int2.const_mul (1 / 2 : ℝ) |>.add (integrable_const (1 / 2 : ℝ))).mono'
      (hmeas 0).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs]
    have ha : |X 0 ω| ^ 2 = X 0 ω ^ 2 := sq_abs (X 0 ω)
    have hsq := sq_nonneg (|X 0 ω| - 1)
    linarith
  have h0_abs_le_one : ∫ ω, |X 0 ω| ∂μ ≤ 1 := by
    calc ∫ ω, |X 0 ω| ∂μ ≤ ∫ ω, (X 0 ω ^ 2 + 1) / 2 ∂μ := by
          refine integral_mono h0_int1.abs ((h0_int2.add (integrable_const 1)).div_const 2) fun ω => ?_
          have ha : |X 0 ω| ^ 2 = X 0 ω ^ 2 := sq_abs (X 0 ω)
          have hsq := sq_nonneg (|X 0 ω| - 1)
          linarith
      _ = (∫ ω, X 0 ω ^ 2 ∂μ + ∫ _ : Ω, (1 : ℝ) ∂μ) / 2 := by
          rw [integral_div, integral_add h0_int2 (integrable_const 1)]
      _ = 1 := by simp [hvar]
  have hone_le_h3 : 1 ≤ ∫ ω, |X 0 ω| ^ 3 ∂μ := by
    have hle : ∀ ω, X 0 ω ^ 2 ≤ (2 * |X 0 ω| ^ 3 + 1) / 3 := fun ω => by
      have ha := abs_nonneg (X 0 ω)
      rw [← sq_abs]
      nlinarith [sq_nonneg (|X 0 ω| - 1)]
    have hintR : Integrable (fun ω => (2 * |X 0 ω| ^ 3 + 1) / 3) μ :=
      ((h3.const_mul 2).add (integrable_const 1)).div_const 3
    have h2 : ∫ ω, X 0 ω ^ 2 ∂μ ≤ ∫ ω, (2 * |X 0 ω| ^ 3 + 1) / 3 ∂μ :=
      integral_mono h0_int2 hintR hle
    rw [hvar, integral_div, integral_add (h3.const_mul 2) (integrable_const 1),
      integral_const_mul, integral_const] at h2
    simp at h2
    linarith
  have hi_int1 : ∀ i, Integrable (X i) μ := fun i =>
    (hid i).symm.integrable_iff.mp h0_int1
  have hi_int2 : ∀ i, Integrable (fun ω => X i ω ^ 2) μ := fun i =>
    ((hid i).symm.comp (measurable_id.pow_const 2)).integrable_iff.mp h0_int2
  have hi_int3 : ∀ i, Integrable (fun ω => |X i ω| ^ 3) μ := fun i =>
    ((hid i).symm.comp (measurable_abs.pow_const 3)).integrable_iff.mp h3
  have hi_mean : ∀ i, ∫ ω, X i ω ∂μ = 0 := fun i => by
    rw [(hid i).integral_eq, hmean]
  have hi_var : ∀ i, ∫ ω, X i ω ^ 2 ∂μ = 1 := fun i => by
    have hcomp := ((hid i).comp (measurable_id.pow_const 2)).integral_eq
    simpa [Function.comp_def] using hcomp.trans hvar
  have hi_m3 : ∀ i, ∫ ω, |X i ω| ^ 3 ∂μ = ∫ ω, |X 0 ω| ^ 3 ∂μ := fun i =>
    ((hid i).comp (measurable_abs.pow_const 3)).integral_eq
  have hi_abs : ∀ i, ∫ ω, |X i ω| ∂μ = ∫ ω, |X 0 ω| ∂μ := fun i =>
    ((hid i).comp measurable_abs).integral_eq
  let ξ : ℕ → Ω → ℝ := fun i ω => c * X i ω
  let W : Ω → ℝ := fun ω => ∑ i ∈ Finset.range n, ξ i ω
  let W_drop : ℕ → Ω → ℝ := fun i ω => ∑ j ∈ (Finset.range n).erase i, ξ j ω
  have hξ_meas : ∀ i, Measurable (ξ i) := fun i => (hmeas i).const_mul c
  have hW_meas : Measurable W := Finset.measurable_sum _ fun i _ => hξ_meas i
  have hWd_meas : ∀ i, Measurable (W_drop i) := fun i => Finset.measurable_sum _ fun j _ => hξ_meas j
  have hW_split : ∀ i ∈ Finset.range n, ∀ ω, W ω = W_drop i ω + ξ i ω := fun i hi ω => by
    dsimp [W, W_drop]
    rw [← Finset.sum_erase_add _ _ hi]
  have hind_ξ : iIndepFun ξ μ := hind.comp (fun _ x => c * x) fun _ => measurable_const_mul c
  have hind_drop : ∀ i, IndepFun (W_drop i) (ξ i) μ := fun i => by
    have h := hind_ξ.indepFun_finsetSum_of_notMem hξ_meas (Finset.notMem_erase i (Finset.range n))
    have heq : (∑ j ∈ (Finset.range n).erase i, ξ j) = W_drop i := by ext ω; simp [W_drop]
    rwa [heq] at h
  have hf_lip : ∀ a b, |steinF' h a - steinF' h b| ≤ 2 * |a - b| :=
    steinF'_lip hh_deriv hh'_cont hh'_bd hh_mean
  have hcont_h : Continuous h := continuous_iff_continuousAt.mpr fun t => (hh_deriv t).continuousAt
  have hcont_f : Continuous (steinF h) := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_steinF hcont_h ⟨|h 0|, fun s => by
      have h1 := smooth_lip_bound hh_deriv hh'_bd 0 s
      rw [sub_zero] at h1
      calc |h s| = |(h s - h 0) + h 0| := by ring_nf
        _ ≤ |h s - h 0| + |h 0| := abs_add_le _ _
        _ ≤ |h 0| + |s| := by linarith⟩ t).differentiableAt.continuousAt
  have hcont_fp : Continuous (steinF' h) := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_steinF' hh_deriv hh'_cont hh'_bd hh_mean t).differentiableAt.continuousAt
  have hW_int : Integrable W μ :=
    integrable_finsetSum _ fun i _ => (hi_int1 i).const_mul c
  have hWd_int : ∀ i, Integrable (W_drop i) μ := fun i =>
    integrable_finsetSum _ fun j _ => (hi_int1 j).const_mul c
  have hfp_bd : ∀ t, |steinF' h t| ≤ |steinF' h 0| + 2 * |t| := fun t => by
    have h1 := hf_lip t 0
    rw [sub_zero] at h1
    calc |steinF' h t| = |(steinF' h t - steinF' h 0) + steinF' h 0| := by ring_nf
      _ ≤ |steinF' h t - steinF' h 0| + |steinF' h 0| := abs_add_le _ _
      _ ≤ |steinF' h 0| + 2 * |t| := by linarith
  have hfpW_int : Integrable (fun ω => steinF' h (W ω)) μ := by
    refine ((integrable_const |steinF' h 0|).add (hW_int.abs.const_mul 2)).mono'
      (hcont_fp.measurable.comp hW_meas).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs]
    exact hfp_bd (W ω)
  have hfpWd_int : ∀ i, Integrable (fun ω => steinF' h (W_drop i ω)) μ := fun i => by
    refine ((integrable_const |steinF' h 0|).add ((hWd_int i).abs.const_mul 2)).mono'
      (hcont_fp.measurable.comp (hWd_meas i)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs]
    exact hfp_bd (W_drop i ω)
  have hf_bd : ∀ t, |steinF h t| ≤ 1 := abs_steinF_le_one hh_deriv hh'_cont hh'_bd hh_mean
  have hfW_int : Integrable (fun ω => steinF h (W ω)) μ :=
    Integrable.of_bound (hcont_f.measurable.comp hW_meas).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hf_bd (W ω))
  have hfWd_int : ∀ i, Integrable (fun ω => steinF h (W_drop i ω)) μ := fun i =>
    Integrable.of_bound (hcont_f.measurable.comp (hWd_meas i)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hf_bd (W_drop i ω))
  have hW_fW_int : Integrable (fun ω => W ω * steinF h (W ω)) μ := by
    refine hW_int.abs.mono' ((hW_meas.mul (hcont_f.measurable.comp hW_meas)).aestronglyMeasurable)
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf_bd (W ω))
  have hξ_fW_int : ∀ i, Integrable (fun ω => ξ i ω * steinF h (W ω)) μ := fun i => by
    refine ((hi_int1 i).const_mul c).abs.mono'
      (((hξ_meas i).mul (hcont_f.measurable.comp hW_meas)).aestronglyMeasurable)
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf_bd (W ω))
  have hξ_fWd_int : ∀ i, Integrable (fun ω => ξ i ω * steinF h (W_drop i ω)) μ := fun i => by
    refine ((hi_int1 i).const_mul c).abs.mono'
      (((hξ_meas i).mul (hcont_f.measurable.comp (hWd_meas i))).aestronglyMeasurable)
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf_bd (W_drop i ω))
  have hξ2_int : ∀ i, Integrable (fun ω => ξ i ω ^ 2) μ := fun i => by
    have heq : (fun ω => ξ i ω ^ 2) = fun ω => c ^ 2 * X i ω ^ 2 := by ext ω; dsimp [ξ]; ring
    rw [heq]
    exact (hi_int2 i).const_mul (c ^ 2)
  have hξ2_fpWd_int : ∀ i, Integrable (fun ω => ξ i ω ^ 2 * steinF' h (W_drop i ω)) μ := fun i => by
    have hind2 : IndepFun (fun ω => steinF' h (W_drop i ω)) (fun ω => ξ i ω ^ 2) μ :=
      (hind_drop i).comp hcont_fp.measurable (measurable_id.pow_const 2)
    have hm := hind2.integrable_mul (hfpWd_int i) (hξ2_int i)
    exact hm.congr (Eventually.of_forall fun ω => by dsimp; ring)
  have h_stein_id : ∀ ω, h (W ω) = steinF' h (W ω) - W ω * steinF h (W ω) := fun ω => by
    dsimp [steinF']
    ring
  have hhW_int : Integrable (fun ω => h (W ω)) μ := by
    have heq : (fun ω => h (W ω)) = fun ω => steinF' h (W ω) - W ω * steinF h (W ω) :=
      funext h_stein_id
    rw [heq]
    exact hfpW_int.sub hW_fW_int
  have h_int_eq : ∫ ω, h (W ω) ∂μ =
      ∑ i ∈ Finset.range n,
        ((n : ℝ)⁻¹ * ∫ ω, (steinF' h (W ω) - steinF' h (W_drop i ω)) ∂μ -
          ∫ ω, (ξ i ω * (steinF h (W ω) - steinF h (W_drop i ω)) -
            ξ i ω ^ 2 * steinF' h (W_drop i ω)) ∂μ) := by
    have h1 : ∫ ω, h (W ω) ∂μ = (∫ ω, steinF' h (W ω) ∂μ) - ∫ ω, W ω * steinF h (W ω) ∂μ := by
      simp_rw [h_stein_id]
      exact integral_sub hfpW_int hW_fW_int
    have h2 : ∫ ω, steinF' h (W ω) ∂μ = ∑ _i ∈ Finset.range n, (n : ℝ)⁻¹ * ∫ ω, steinF' h (W ω) ∂μ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ hn_pos.ne', one_mul]
    have h3s : ∫ ω, W ω * steinF h (W ω) ∂μ = ∑ i ∈ Finset.range n, ∫ ω, ξ i ω * steinF h (W ω) ∂μ := by
      have heq : (fun ω => W ω * steinF h (W ω)) = fun ω => ∑ i ∈ Finset.range n, ξ i ω * steinF h (W ω) := by
        ext ω; dsimp [W]; rw [Finset.sum_mul]
      rw [heq, integral_finsetSum _ fun i _ => hξ_fW_int i]
    have hdrop0 : ∀ i, ∫ ω, ξ i ω * steinF h (W_drop i ω) ∂μ = 0 := fun i => by
      have hind_f : IndepFun (ξ i) (fun ω => steinF h (W_drop i ω)) μ :=
        (hind_drop i).symm.comp measurable_id hcont_f.measurable
      rw [hind_f.integral_fun_mul_eq_mul_integral (hξ_meas i).aestronglyMeasurable
        (hcont_f.measurable.comp (hWd_meas i)).aestronglyMeasurable]
      have hξm : ∫ ω, ξ i ω ∂μ = 0 := by
        dsimp [ξ]; rw [integral_const_mul, hi_mean i, mul_zero]
      rw [hξm, zero_mul]
    have hdrop2 : ∀ i, ∫ ω, ξ i ω ^ 2 * steinF' h (W_drop i ω) ∂μ =
        (n : ℝ)⁻¹ * ∫ ω, steinF' h (W_drop i ω) ∂μ := fun i => by
      have hind_f : IndepFun (fun ω => ξ i ω ^ 2) (fun ω => steinF' h (W_drop i ω)) μ :=
        (hind_drop i).symm.comp (measurable_id.pow_const 2) hcont_fp.measurable
      rw [hind_f.integral_fun_mul_eq_mul_integral ((hξ_meas i).pow_const 2).aestronglyMeasurable
        (hcont_fp.measurable.comp (hWd_meas i)).aestronglyMeasurable]
      have hξv : ∫ ω, ξ i ω ^ 2 ∂μ = (n : ℝ)⁻¹ := by
        have heq : (fun ω => ξ i ω ^ 2) = fun ω => c ^ 2 * X i ω ^ 2 := by ext ω; dsimp [ξ]; ring
        rw [heq, integral_const_mul, hi_var i, mul_one, hc_sq]
      rw [hξv]
    rw [h1, h2, h3s, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi1 : ∫ ω, (steinF' h (W ω) - steinF' h (W_drop i ω)) ∂μ =
        (∫ ω, steinF' h (W ω) ∂μ) - ∫ ω, steinF' h (W_drop i ω) ∂μ :=
      integral_sub hfpW_int (hfpWd_int i)
    have hi2 : ∫ ω, (ξ i ω * (steinF h (W ω) - steinF h (W_drop i ω)) -
        ξ i ω ^ 2 * steinF' h (W_drop i ω)) ∂μ =
        ((∫ ω, ξ i ω * steinF h (W ω) ∂μ) - ∫ ω, ξ i ω * steinF h (W_drop i ω) ∂μ) -
          ∫ ω, ξ i ω ^ 2 * steinF' h (W_drop i ω) ∂μ := by
      have ha : Integrable (fun ω => ξ i ω * (steinF h (W ω) - steinF h (W_drop i ω))) μ := by
        have heq : (fun ω => ξ i ω * (steinF h (W ω) - steinF h (W_drop i ω))) =
            fun ω => ξ i ω * steinF h (W ω) - ξ i ω * steinF h (W_drop i ω) := by ext ω; ring
        rw [heq]; exact (hξ_fW_int i).sub (hξ_fWd_int i)
      rw [integral_sub ha (hξ2_fpWd_int i)]
      have heq : (fun ω => ξ i ω * (steinF h (W ω) - steinF h (W_drop i ω))) =
          fun ω => ξ i ω * steinF h (W ω) - ξ i ω * steinF h (W_drop i ω) := by ext ω; ring
      rw [heq, integral_sub (hξ_fW_int i) (hξ_fWd_int i)]
    rw [hi1, hi2, hdrop0 i, hdrop2 i]
    ring
  have hW_eq : ∀ ω, c * ∑ i ∈ Finset.range n, X i ω = W ω := fun ω => by
    dsimp [W, ξ]; rw [Finset.mul_sum]
  change |∫ ω, h (c * ∑ i ∈ Finset.range n, X i ω) ∂μ| ≤ 3 * c * ∫ ω, |X 0 ω| ^ 3 ∂μ
  simp_rw [hW_eq]
  rw [h_int_eq]
  have hterm_bd : ∀ i ∈ Finset.range n,
      |(n : ℝ)⁻¹ * ∫ ω, (steinF' h (W ω) - steinF' h (W_drop i ω)) ∂μ -
        ∫ ω, (ξ i ω * (steinF h (W ω) - steinF h (W_drop i ω)) -
          ξ i ω ^ 2 * steinF' h (W_drop i ω)) ∂μ| ≤
      3 * c ^ 3 * ∫ ω, |X 0 ω| ^ 3 ∂μ := fun i hi => by
    have h1 : |(n : ℝ)⁻¹ * ∫ ω, (steinF' h (W ω) - steinF' h (W_drop i ω)) ∂μ| ≤
        2 * c ^ 3 * ∫ ω, |X 0 ω| ∂μ := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      have hint1 : |∫ ω, (steinF' h (W ω) - steinF' h (W_drop i ω)) ∂μ| ≤
          ∫ ω, (2 * c) * |X i ω| ∂μ := by
        calc |∫ ω, (steinF' h (W ω) - steinF' h (W_drop i ω)) ∂μ|
            = ‖∫ ω, (steinF' h (W ω) - steinF' h (W_drop i ω)) ∂μ‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ ω, ‖steinF' h (W ω) - steinF' h (W_drop i ω)‖ ∂μ := norm_integral_le_integral_norm _
          _ ≤ ∫ ω, (2 * c) * |X i ω| ∂μ := by
            refine integral_mono (hfpW_int.sub (hfpWd_int i)).norm ((hi_int1 i).abs.const_mul (2 * c)) fun ω => ?_
            rw [Real.norm_eq_abs]
            have hlip := hf_lip (W ω) (W_drop i ω)
            have hdiff : W ω - W_drop i ω = ξ i ω := by linarith [hW_split i hi ω]
            rw [hdiff, show ξ i ω = c * X i ω from rfl, abs_mul, abs_of_nonneg hc_pos.le] at hlip
            linarith
      rw [integral_const_mul, hi_abs i] at hint1
      have hmul := mul_le_mul_of_nonneg_left hint1 (inv_nonneg.mpr hn_pos.le)
      refine hmul.trans_eq ?_
      rw [← hc_sq]
      ring
    have h2 : |∫ ω, (ξ i ω * (steinF h (W ω) - steinF h (W_drop i ω)) -
          ξ i ω ^ 2 * steinF' h (W_drop i ω)) ∂μ| ≤
        c ^ 3 * ∫ ω, |X 0 ω| ^ 3 ∂μ := by
      have ha : Integrable (fun ω => ξ i ω * (steinF h (W ω) - steinF h (W_drop i ω)) -
          ξ i ω ^ 2 * steinF' h (W_drop i ω)) μ := by
        have ha1 : Integrable (fun ω => ξ i ω * (steinF h (W ω) - steinF h (W_drop i ω))) μ := by
          have heq : (fun ω => ξ i ω * (steinF h (W ω) - steinF h (W_drop i ω))) =
              fun ω => ξ i ω * steinF h (W ω) - ξ i ω * steinF h (W_drop i ω) := by ext ω; ring
          rw [heq]; exact (hξ_fW_int i).sub (hξ_fWd_int i)
        exact ha1.sub (hξ2_fpWd_int i)
      calc |∫ ω, (ξ i ω * (steinF h (W ω) - steinF h (W_drop i ω)) -
              ξ i ω ^ 2 * steinF' h (W_drop i ω)) ∂μ|
          = ‖∫ ω, (ξ i ω * (steinF h (W ω) - steinF h (W_drop i ω)) -
              ξ i ω ^ 2 * steinF' h (W_drop i ω)) ∂μ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ ω, ‖ξ i ω * (steinF h (W ω) - steinF h (W_drop i ω)) -
              ξ i ω ^ 2 * steinF' h (W_drop i ω)‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ ω, c ^ 3 * |X i ω| ^ 3 ∂μ := by
          refine integral_mono ha.norm ((hi_int3 i).const_mul (c ^ 3)) fun ω => ?_
          rw [Real.norm_eq_abs, hW_split i hi ω]
          have htay := steinF_taylor_err hh_deriv hh'_cont hh'_bd hh_mean (W_drop i ω) (ξ i ω)
          have hpow : |ξ i ω| ^ 3 = c ^ 3 * |X i ω| ^ 3 := by
            dsimp [ξ]; rw [abs_mul, abs_of_nonneg hc_pos.le, mul_pow]
          linarith
        _ = c ^ 3 * ∫ ω, |X 0 ω| ^ 3 ∂μ := by rw [integral_const_mul, hi_m3 i]
    have htri := abs_sub ((n : ℝ)⁻¹ * ∫ ω, (steinF' h (W ω) - steinF' h (W_drop i ω)) ∂μ)
      (∫ ω, (ξ i ω * (steinF h (W ω) - steinF h (W_drop i ω)) -
        ξ i ω ^ 2 * steinF' h (W_drop i ω)) ∂μ)
    have hc3_nonneg : 0 ≤ c ^ 3 := pow_nonneg hc_pos.le 3
    have habs_le3 : ∫ ω, |X 0 ω| ∂μ ≤ ∫ ω, |X 0 ω| ^ 3 ∂μ := h0_abs_le_one.trans hone_le_h3
    linarith [mul_le_mul_of_nonneg_left habs_le3 (by positivity : 0 ≤ 2 * c ^ 3)]
  calc |∑ i ∈ Finset.range n,
        ((n : ℝ)⁻¹ * ∫ ω, (steinF' h (W ω) - steinF' h (W_drop i ω)) ∂μ -
          ∫ ω, (ξ i ω * (steinF h (W ω) - steinF h (W_drop i ω)) -
            ξ i ω ^ 2 * steinF' h (W_drop i ω)) ∂μ)|
      ≤ ∑ i ∈ Finset.range n,
          |(n : ℝ)⁻¹ * ∫ ω, (steinF' h (W ω) - steinF' h (W_drop i ω)) ∂μ -
            ∫ ω, (ξ i ω * (steinF h (W ω) - steinF h (W_drop i ω)) -
              ξ i ω ^ 2 * steinF' h (W_drop i ω)) ∂μ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range n, 3 * c ^ 3 * ∫ ω, |X 0 ω| ^ 3 ∂μ := Finset.sum_le_sum hterm_bd
    _ = 3 * c * ∫ ω, |X 0 ω| ^ 3 ∂μ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        calc (n : ℝ) * (3 * c ^ 3 * ∫ ω, |X 0 ω| ^ 3 ∂μ)
            = 3 * ((n : ℝ) * c ^ 3) * ∫ ω, |X 0 ω| ^ 3 ∂μ := by ring
          _ = 3 * c * ∫ ω, |X 0 ω| ^ 3 ∂μ := by rw [hnc3]

end SteinHelpers

private noncomputable def smoothF (F : ℝ → ℝ) (ε x : ℝ) : ℝ :=
  ∫ z : ℝ, F (x + ε * z) * stdPhi z

private noncomputable def smoothF' (F : ℝ → ℝ) (ε x : ℝ) : ℝ :=
  ∫ u : ℝ, F u * (ε⁻¹ ^ 2 * (ε⁻¹ * (u - x)) * stdPhi (ε⁻¹ * (u - x)))

private lemma smoothF_integrable {F : ℝ → ℝ} (hF : LipschitzWith 1 F) (ε x : ℝ) :
    Integrable (fun z : ℝ => F (x + ε * z) * stdPhi z) volume := by
  have hbd : ∀ z, |F (x + ε * z)| ≤ |F x| + |ε| * |z| := fun z => by
    have h1 := hF.dist_le_mul (x + ε * z) x
    simp only [Real.dist_eq, add_sub_cancel_left, NNReal.coe_one, one_mul, abs_mul] at h1
    calc |F (x + ε * z)| = |(F (x + ε * z) - F x) + F x| := by ring_nf
      _ ≤ |F (x + ε * z) - F x| + |F x| := abs_add_le _ _
      _ ≤ |F x| + |ε| * |z| := by linarith
  have h1_int : Integrable (fun z : ℝ => |z| * stdPhi z) volume := by
    simpa [pow_one] using stdPhi_poly_integrable 1
  have hdom : Integrable (fun z => |F x| * stdPhi z + |ε| * (|z| * stdPhi z)) volume :=
    (stdPhi_integrable.const_mul |F x|).add (h1_int.const_mul |ε|)
  refine hdom.mono' ((hF.continuous.comp (by fun_prop)).mul stdPhi_cont).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdPhi_nonneg z)]
  nlinarith [hbd z, stdPhi_nonneg z]

private lemma abs_smoothF_sub_le {F : ℝ → ℝ} (hF : LipschitzWith 1 F) {ε : ℝ} (hε : 0 < ε)
    (x : ℝ) :
    |smoothF F ε x - F x| ≤ ε := by
  dsimp [smoothF]
  have hconst : F x = ∫ z : ℝ, F x * stdPhi z := by
    rw [integral_const_mul, stdPhi_integral_one, mul_one]
  conv_lhs => arg 1; arg 2; rw [hconst]
  rw [← integral_sub (smoothF_integrable hF ε x) (stdPhi_integrable.const_mul (F x))]
  have h1_int : Integrable (fun z : ℝ => |z| * stdPhi z) volume := by
    simpa [pow_one] using stdPhi_poly_integrable 1
  have hint_bd : Integrable (fun z : ℝ => ε * (|z| * stdPhi z)) volume :=
    h1_int.const_mul ε
  calc |∫ z : ℝ, (F (x + ε * z) * stdPhi z - F x * stdPhi z)|
      = ‖∫ z : ℝ, (F (x + ε * z) * stdPhi z - F x * stdPhi z)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ z : ℝ, ‖F (x + ε * z) * stdPhi z - F x * stdPhi z‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z : ℝ, ε * (|z| * stdPhi z) := by
      refine integral_mono ((smoothF_integrable hF ε x).sub (stdPhi_integrable.const_mul _)).norm hint_bd
        fun z => ?_
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (stdPhi_nonneg z)]
      have h1 : |F (x + ε * z) - F x| ≤ ε * |z| := by
        have hl := hF.dist_le_mul (x + ε * z) x
        simpa [Real.dist_eq, abs_mul, abs_of_pos hε] using hl
      nlinarith [stdPhi_nonneg z]
    _ = ε * (2 * stdPhi 0) := by rw [integral_const_mul, stdPhi_abs_mul_integral]
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left two_mul_stdPhi_zero_le_one hε.le
    _ = ε := mul_one ε

private lemma smoothF_lip {F : ℝ → ℝ} (hF : LipschitzWith 1 F) (ε : ℝ) :
    LipschitzWith 1 (smoothF F ε) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, smoothF]
  rw [← integral_sub (smoothF_integrable hF ε x) (smoothF_integrable hF ε y)]
  calc |∫ z : ℝ, (F (x + ε * z) * stdPhi z - F (y + ε * z) * stdPhi z)|
      = ‖∫ z : ℝ, (F (x + ε * z) * stdPhi z - F (y + ε * z) * stdPhi z)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ z : ℝ, ‖F (x + ε * z) * stdPhi z - F (y + ε * z) * stdPhi z‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z : ℝ, |x - y| * stdPhi z := by
      refine integral_mono ((smoothF_integrable hF ε x).sub (smoothF_integrable hF ε y)).norm
        (stdPhi_integrable.const_mul |x - y|) fun z => ?_
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (stdPhi_nonneg z)]
      have hl := hF.dist_le_mul (x + ε * z) (y + ε * z)
      have hsub : x + ε * z - (y + ε * z) = x - y := by ring
      simp only [Real.dist_eq, hsub, NNReal.coe_one, one_mul] at hl
      exact mul_le_mul_of_nonneg_right hl (stdPhi_nonneg z)
    _ = |x - y| := by rw [integral_const_mul, stdPhi_integral_one, mul_one]

private lemma smoothF_eq_cov {F : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    smoothF F ε x = ∫ u : ℝ, F u * (ε⁻¹ * stdPhi (ε⁻¹ * (u - x))) := by
  dsimp [smoothF]
  have h1 : ∫ z : ℝ, F (x + ε * z) * stdPhi z =
      ε⁻¹ * ∫ t : ℝ, F (x + t) * stdPhi (ε⁻¹ * t) := by
    have hm := Measure.integral_comp_mul_left (fun t => F (x + t) * stdPhi (ε⁻¹ * t)) ε
    simp only [smul_eq_mul, abs_of_pos (inv_pos.mpr hε)] at hm
    have heq : (fun z => F (x + ε * z) * stdPhi (ε⁻¹ * (ε * z))) =
        fun z => F (x + ε * z) * stdPhi z := by
      ext z; rw [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
    rw [heq] at hm
    exact hm
  have h2 : ∫ t : ℝ, F (x + t) * stdPhi (ε⁻¹ * t) =
      ∫ u : ℝ, F u * stdPhi (ε⁻¹ * (u - x)) := by
    simpa [add_sub_cancel_left] using
      integral_add_left_eq_self (μ := (volume : Measure ℝ)) (fun u => F u * stdPhi (ε⁻¹ * (u - x))) x
  rw [h1, h2, ← integral_const_mul]
  congr 1
  ext u
  ring

private lemma hasDerivAt_and_cont_smoothF {F : ℝ → ℝ} (hF : LipschitzWith 1 F) {ε : ℝ} (hε : 0 < ε) :
    (∀ x, HasDerivAt (smoothF F ε) (smoothF' F ε x) x) ∧ Continuous (smoothF' F ε) := by
  have heq_f : smoothF F ε = fun x => ∫ u : ℝ, F u * (ε⁻¹ * stdPhi (ε⁻¹ * (u - x))) :=
    funext (smoothF_eq_cov hε)
  have hdom_ball : ∀ x₀ : ℝ, ∃ bound : ℝ → ℝ, Integrable bound volume ∧
      (∀ᵐ u ∂volume, ∀ x ∈ ball x₀ 1,
        ‖F u * (ε⁻¹ ^ 2 * (ε⁻¹ * (u - x)) * stdPhi (ε⁻¹ * (u - x)))‖ ≤ bound u) := fun x₀ => by
    let C₁ : ℝ := Real.exp (ε⁻¹ ^ 2 / 2) * Real.sqrt (2 * Real.pi)
    let bound : ℝ → ℝ := fun u =>
      (|F 0| + |u|) * (ε⁻¹ ^ 2 * (|ε⁻¹ * (u - x₀)| + ε⁻¹) * C₁ *
        stdPhi (Real.sqrt 2⁻¹ * (ε⁻¹ * (u - x₀))))
    -- Better: split (|F 0| + |u|) * (|u - x₀| + 1) as poly in (u - x₀) * stdPhi( (u - x₀)/(√2 ε) )!
    let w : ℝ → ℝ := fun u => Real.sqrt 2⁻¹ * (ε⁻¹ * (u - x₀))
    let K0 : ℝ := (|F 0| + |x₀|) * ε⁻¹ ^ 3 * C₁
    let K1 : ℝ := ((|F 0| + |x₀|) * (Real.sqrt 2 * ε⁻¹ ^ 2) + |x₀| * 0 + Real.sqrt 2 * ε⁻¹ ^ 3) * C₁
    -- Wait: let's write bound cleanly using a sum of 3 integrable terms directly in `w u`:
    -- |u| ≤ |x₀| + |u - x₀| = |x₀| + √2 * ε * |w u|, and |ε⁻¹ * (u - x₀)| = √2 * |w u|!
    let M0 : ℝ := |F 0| + |x₀|
    let M1 : ℝ := Real.sqrt 2 * ε
    have h_u_bd : ∀ u, |F u| ≤ M0 + M1 * |w u| := fun u => by
      have h1 : |F u| ≤ |F 0| + |u| := hF.abs_le_add_const u
      have h2 : |u| ≤ |x₀| + |u - x₀| := by
        calc |u| = |x₀ + (u - x₀)| := by ring_nf
          _ ≤ |x₀| + |u - x₀| := abs_add_le _ _
      have h3 : |u - x₀| = M1 * |w u| := by
        dsimp [M1, w]
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < Real.sqrt 2⁻¹),
          abs_of_pos (inv_pos.mpr hε), Real.sqrt_inv]
        have hs2 : Real.sqrt 2 ≠ 0 := by positivity
        field_simp [hε.ne', hs2]
      linarith
    have h_diff_bd : ∀ x ∈ ball x₀ 1, ∀ u,
        |ε⁻¹ * (u - x)| ≤ Real.sqrt 2 * |w u| + ε⁻¹ := fun x hx u => by
      have hx_bd : |u - x| ≤ |u - x₀| + 1 := by
        have hd : |x₀ - x| < 1 := by simpa [Real.dist_eq, abs_sub_comm] using hx
        calc |u - x| = |(u - x₀) + (x₀ - x)| := by ring_nf
          _ ≤ |u - x₀| + |x₀ - x| := abs_add_le _ _
          _ ≤ |u - x₀| + 1 := by linarith
      have hw : |ε⁻¹ * (u - x₀)| = Real.sqrt 2 * |w u| := by
        have hs2 : Real.sqrt 2 ≠ 0 := by positivity
        dsimp [w]
        simp only [abs_mul, abs_of_pos (inv_pos.mpr hε), Real.sqrt_inv, abs_inv,
          abs_of_pos (by positivity : 0 < Real.sqrt 2)]
        field_simp [hs2]
      calc |ε⁻¹ * (u - x)| = ε⁻¹ * |u - x| := by rw [abs_mul, abs_of_pos (inv_pos.mpr hε)]
        _ ≤ ε⁻¹ * (|u - x₀| + 1) := mul_le_mul_of_nonneg_left hx_bd (inv_nonneg.mpr hε.le)
        _ = |ε⁻¹ * (u - x₀)| + ε⁻¹ := by rw [abs_mul, abs_of_pos (inv_pos.mpr hε)]; ring
        _ = Real.sqrt 2 * |w u| + ε⁻¹ := by rw [hw]
    have h_phi_bd : ∀ x ∈ ball x₀ 1, ∀ u,
        stdPhi (ε⁻¹ * (u - x)) ≤ Real.exp (ε⁻¹ ^ 2) * stdPhi (w u) := fun x hx u => by
      have hd : |x₀ - x| ≤ 1 := (by simpa [Real.dist_eq, abs_sub_comm] using hx : |x₀ - x| < 1).le
      have hsq : (ε⁻¹ * (u - x₀)) ^ 2 ≤ 2 * (ε⁻¹ * (u - x)) ^ 2 + 2 * ε⁻¹ ^ 2 := by
        have heq : ε⁻¹ * (u - x₀) = ε⁻¹ * (u - x) + ε⁻¹ * (x - x₀) := by ring
        rw [heq]
        have h1 : |ε⁻¹ * (x - x₀)| ≤ ε⁻¹ := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hε), abs_sub_comm]
          exact mul_le_of_le_one_right (inv_nonneg.mpr hε.le) hd
        have h2 : (ε⁻¹ * (x - x₀)) ^ 2 ≤ ε⁻¹ ^ 2 := by nlinarith [abs_nonneg (ε⁻¹ * (x - x₀)), sq_abs (ε⁻¹ * (x - x₀))]
        nlinarith [sq_nonneg (ε⁻¹ * (u - x) - ε⁻¹ * (x - x₀))]
      have hw_sq : w u ^ 2 = (ε⁻¹ * (u - x₀)) ^ 2 / 2 := by
        dsimp [w]
        rw [mul_pow, Real.sq_sqrt (by positivity), inv_mul_eq_div]
      have hexp_le : -(ε⁻¹ * (u - x)) ^ 2 / 2 ≤ -(w u) ^ 2 / 2 + ε⁻¹ ^ 2 := by
        nlinarith [sq_nonneg ε⁻¹]
      rw [stdPhi_eq, stdPhi_eq]
      calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(ε⁻¹ * (u - x)) ^ 2 / 2)
          ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(w u) ^ 2 / 2 + ε⁻¹ ^ 2) := by
            gcongr
        _ = Real.exp (ε⁻¹ ^ 2) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(w u) ^ 2 / 2)) := by
            rw [Real.exp_add]; ring
    let A0 : ℝ := ε⁻¹ ^ 2 * Real.exp (ε⁻¹ ^ 2) * (M0 * ε⁻¹)
    let A1 : ℝ := ε⁻¹ ^ 2 * Real.exp (ε⁻¹ ^ 2) * (M0 * Real.sqrt 2 + M1 * ε⁻¹)
    let A2 : ℝ := ε⁻¹ ^ 2 * Real.exp (ε⁻¹ ^ 2) * (M1 * Real.sqrt 2)
    let bound' : ℝ → ℝ := fun u =>
      A0 * stdPhi (w u) + A1 * (|w u| * stdPhi (w u)) + A2 * (|w u| ^ 2 * stdPhi (w u))
    have hint_w : ∀ k : ℕ, Integrable (fun u => |w u| ^ k * stdPhi (w u)) volume := fun k => by
      let α : ℝ := Real.sqrt 2⁻¹ * ε⁻¹
      have hα : α ≠ 0 := by positivity
      have hw_eq : (fun u => |w u| ^ k * stdPhi (w u)) =
          fun u => (fun s => |s| ^ k * stdPhi s) (α * u - α * x₀) := by
        ext u; dsimp [w, α]; ring_nf
      rw [hw_eq]
      have hk := (stdPhi_poly_integrable k).comp_sub_right (α * x₀) |>.comp_mul_left' hα
      simpa [Function.comp_def, α] using hk
    have hint_w0 : Integrable (fun u => stdPhi (w u)) volume := by
      simpa [pow_zero] using hint_w 0
    have hint_w1 : Integrable (fun u => |w u| * stdPhi (w u)) volume := by
      simpa [pow_one] using hint_w 1
    refine ⟨bound', ((hint_w0.const_mul A0).add (hint_w1.const_mul A1)).add ((hint_w 2).const_mul A2),
      Eventually.of_forall fun u x hx => ?_⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (sq_nonneg ε⁻¹), abs_of_nonneg (stdPhi_nonneg _)]
    have h1 := h_u_bd u
    have h2 := h_diff_bd x hx u
    have h3 := h_phi_bd x hx u
    have hw0 : 0 ≤ |w u| := abs_nonneg _
    have hphi_w : 0 ≤ stdPhi (w u) := stdPhi_nonneg _
    have hprod1 : |F u| * (ε⁻¹ ^ 2 * |ε⁻¹ * (u - x)|) ≤
        (M0 + M1 * |w u|) * (ε⁻¹ ^ 2 * (Real.sqrt 2 * |w u| + ε⁻¹)) :=
      mul_le_mul (h1.trans_eq rfl) (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
        (by positivity) (by positivity)
    calc |F u| * (ε⁻¹ ^ 2 * |ε⁻¹ * (u - x)| * stdPhi (ε⁻¹ * (u - x)))
        = (|F u| * (ε⁻¹ ^ 2 * |ε⁻¹ * (u - x)|)) * stdPhi (ε⁻¹ * (u - x)) := by ring
      _ ≤ ((M0 + M1 * |w u|) * (ε⁻¹ ^ 2 * (Real.sqrt 2 * |w u| + ε⁻¹))) *
            (Real.exp (ε⁻¹ ^ 2) * stdPhi (w u)) :=
          mul_le_mul hprod1 h3 (stdPhi_nonneg _) (by positivity)
      _ = bound' u := by dsimp [bound', A0, A1, A2]; ring
  constructor
  · intro x₀
    rw [heq_f]
    obtain ⟨bound, hbound_int, hbound_ae⟩ := hdom_ball x₀
    let G : ℝ → ℝ → ℝ := fun x u => F u * (ε⁻¹ * stdPhi (ε⁻¹ * (u - x)))
    let G' : ℝ → ℝ → ℝ := fun x u => F u * (ε⁻¹ ^ 2 * (ε⁻¹ * (u - x)) * stdPhi (ε⁻¹ * (u - x)))
    have hmeas_G : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (G x) volume :=
      Eventually.of_forall fun x =>
        (hF.continuous.mul ((continuous_const.mul (stdPhi_cont.comp (by fun_prop))))).aestronglyMeasurable
    have hG_int : Integrable (G x₀) volume := by
      have hsh : Integrable (fun t => F (x₀ + t) * stdPhi (ε⁻¹ * t)) volume := by
        have hcomp := (smoothF_integrable hF ε x₀).comp_mul_left' (inv_ne_zero hε.ne')
        refine hcomp.congr (Eventually.of_forall fun t => ?_)
        dsimp only
        rw [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
      have hsh2 := hsh.comp_sub_right x₀
      refine (hsh2.const_mul ε⁻¹).congr (Eventually.of_forall fun u => ?_)
      simp only [G, add_sub_cancel]
      ring
    have hG'_meas : AEStronglyMeasurable (G' x₀) volume :=
      (hF.continuous.mul ((continuous_const.mul (by fun_prop : Continuous fun u => ε⁻¹ * (u - x₀))).mul
        (stdPhi_cont.comp (by fun_prop)))).aestronglyMeasurable
    have hdiff : ∀ᵐ u ∂volume, ∀ x ∈ ball x₀ 1, HasDerivAt (G · u) (G' x u) x :=
      Eventually.of_forall fun u x _ => by
        have hin : HasDerivAt (fun s : ℝ => ε⁻¹ * (u - s)) (-ε⁻¹) x :=
          (((hasDerivAt_id x).const_sub u).const_mul ε⁻¹).congr_deriv (by ring)
        have hphi := (hasDerivAt_stdPhi (ε⁻¹ * (u - x))).comp x hin
        have hmul := (hphi.const_mul ε⁻¹).const_mul (F u)
        exact hmul.congr_deriv (by dsimp [G']; ring)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x₀ one_pos)
      hmeas_G hG_int hG'_meas hbound_ae hbound_int hdiff).2
  · rw [continuous_iff_continuousAt]
    intro x₀
    obtain ⟨bound, hbound_int, hbound_ae⟩ := hdom_ball x₀
    have hcontOn : ContinuousOn (smoothF' F ε) (ball x₀ 1) := by
      refine continuousOn_of_dominated
        (fun x _ => (hF.continuous.mul ((continuous_const.mul (by fun_prop : Continuous fun u => ε⁻¹ * (u - x))).mul
          (stdPhi_cont.comp (by fun_prop)))).aestronglyMeasurable)
        (fun x hx => by
          filter_upwards [hbound_ae] with u hu
          exact hu x hx)
        hbound_int
        (Eventually.of_forall fun u => (continuous_const.mul
          ((continuous_const.mul (by fun_prop : Continuous fun x => ε⁻¹ * (u - x))).mul
            (stdPhi_cont.comp (by fun_prop : Continuous fun x => ε⁻¹ * (u - x))))).continuousOn)
    exact (hcontOn x₀ (Metric.mem_ball_self one_pos)).continuousAt (Metric.ball_mem_nhds x₀ one_pos)

private lemma smoothF'_abs_le_one {F : ℝ → ℝ} (hF : LipschitzWith 1 F) {ε : ℝ} (hε : 0 < ε)
    (x : ℝ) :
    |smoothF' F ε x| ≤ 1 := by
  have hd := (hasDerivAt_and_cont_smoothF hF hε).1 x
  have hlim := hd.tendsto_slope_zero
  have hbd : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖t⁻¹ • (smoothF F ε (x + t) - smoothF F ε x)‖ ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    rw [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_inv]
    have hlip := (smoothF_lip hF ε).dist_le_mul (x + t) x
    simp only [Real.dist_eq, add_sub_cancel_left, NNReal.coe_one, one_mul] at hlip
    rw [← div_eq_inv_mul, div_le_one (abs_pos.mpr ht)]
    exact hlip
  have hnorm : ‖smoothF' F ε x‖ ≤ 1 := le_of_tendsto hlim.norm hbd
  simpa [Real.norm_eq_abs] using hnorm

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (h3 : Integrable (fun ω => |X 0 ω| ^ 3) μ)
    (hmean : ∫ ω, X 0 ω ∂μ = 0) (hvar : ∫ ω, X 0 ω ^ 2 ∂μ = 1)
    (F : ℝ → ℝ) (hF : LipschitzWith 1 F) (n : ℕ) (hn : 1 ≤ n) :
    |∫ ω, F ((n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ i ∈ Finset.range n, X i ω) ∂μ -
        ∫ y, F y ∂(gaussianReal 0 1)| ≤
      3 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∫ ω, |X 0 ω| ^ 3 ∂μ := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  let ε : ℝ := δ / 2
  have hε : 0 < ε := by positivity
  let G : ℝ → ℝ := smoothF F ε
  let G' : ℝ → ℝ := smoothF' F ε
  obtain ⟨hG_deriv, hG'_cont⟩ := hasDerivAt_and_cont_smoothF hF hε
  have hG'_bd : ∀ t, |G' t| ≤ 1 := smoothF'_abs_le_one hF hε
  let mG : ℝ := ∫ t : ℝ, G t * stdPhi t
  let h : ℝ → ℝ := fun t => G t - mG
  have hh_deriv : ∀ t, HasDerivAt h (G' t) t := fun t => (hG_deriv t).sub_const mG
  have hG_bd : ∀ t, |G t| ≤ |G 0| + |t| := (smoothF_lip hF ε).abs_le_add_const
  have hG_int : Integrable (fun t => G t * stdPhi t) volume :=
    integral_h_mul_stdPhi_integrable (smoothF_lip hF ε).continuous ⟨|G 0|, hG_bd⟩
  have hh_mean : ∫ t : ℝ, h t * stdPhi t = 0 := by
    have heq : (fun t => h t * stdPhi t) = fun t => G t * stdPhi t - mG * stdPhi t := by
      ext t; dsimp [h]; ring
    rw [heq, integral_sub hG_int (stdPhi_integrable.const_mul mG), integral_const_mul,
      stdPhi_integral_one, mul_one, sub_self]
  have h_smooth := theorem_11_smooth μ X hmeas hind hid h3 hmean hvar hh_deriv hG'_cont hG'_bd hh_mean n hn
  let W : Ω → ℝ := fun ω => (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ i ∈ Finset.range n, X i ω
  have hW_meas : Measurable W :=
    (Finset.measurable_sum _ fun i _ => hmeas i).const_mul _
  have h0_int2 : Integrable (fun ω => X 0 ω ^ 2) μ := by
    refine (h3.const_mul (2 / 3 : ℝ) |>.add (integrable_const (1 / 3 : ℝ))).mono'
      ((hmeas 0).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    nlinarith [abs_nonneg (X 0 ω), sq_nonneg (|X 0 ω| - 1)]
  have h0_int1 : Integrable (X 0) μ := by
    refine (h0_int2.const_mul (1 / 2 : ℝ) |>.add (integrable_const (1 / 2 : ℝ))).mono'
      (hmeas 0).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs]
    have ha : |X 0 ω| ^ 2 = X 0 ω ^ 2 := sq_abs (X 0 ω)
    have hsq := sq_nonneg (|X 0 ω| - 1)
    linarith
  have hW_int : Integrable W μ :=
    (integrable_finsetSum _ fun i _ => (hid i).symm.integrable_iff.mp h0_int1).const_mul _
  have hFW_int : Integrable (fun ω => F (W ω)) μ := by
    refine ((integrable_const |F 0|).add hW_int.abs).mono'
      (hF.continuous.measurable.comp hW_meas).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    exact hF.abs_le_add_const (W ω)
  have hGW_int : Integrable (fun ω => G (W ω)) μ := by
    refine ((integrable_const |G 0|).add hW_int.abs).mono'
      ((smoothF_lip hF ε).continuous.measurable.comp hW_meas).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    exact hG_bd (W ω)
  have hF_gauss_int : Integrable F (gaussianReal 0 1) := by
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero, integrable_withDensity_iff
      (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    have heq : (fun x => F x * (gaussianPDF 0 1 x).toReal) = fun x => F x * stdPhi x := by
      ext x; rw [toReal_gaussianPDF]; rfl
    rw [heq]
    exact integral_h_mul_stdPhi_integrable hF.continuous ⟨|F 0|, hF.abs_le_add_const⟩
  have hG_gauss_int : Integrable G (gaussianReal 0 1) := by
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero, integrable_withDensity_iff
      (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    have heq : (fun x => G x * (gaussianPDF 0 1 x).toReal) = fun x => G x * stdPhi x := by
      ext x; rw [toReal_gaussianPDF]; rfl
    rw [heq]
    exact hG_int
  have h_diff1 : |∫ ω, (F (W ω) - G (W ω)) ∂μ| ≤ ε := by
    calc |∫ ω, (F (W ω) - G (W ω)) ∂μ|
        = ‖∫ ω, (F (W ω) - G (W ω)) ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ ω, ‖F (W ω) - G (W ω)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Ω, ε ∂μ := by
        refine integral_mono (hFW_int.sub hGW_int).norm (integrable_const ε) fun ω => ?_
        rw [Real.norm_eq_abs, abs_sub_comm]
        exact abs_smoothF_sub_le hF hε (W ω)
      _ = ε := by simp
  have h_diff2 : |∫ y, F y ∂(gaussianReal 0 1) - mG| ≤ ε := by
    have hmG : mG = ∫ y, G y ∂(gaussianReal 0 1) := by
      rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
      dsimp [mG, stdPhi]
      congr 1; ext y; rw [mul_comm]
    rw [hmG, ← integral_sub hF_gauss_int hG_gauss_int]
    calc |∫ y, (F y - G y) ∂(gaussianReal 0 1)|
        = ‖∫ y, (F y - G y) ∂(gaussianReal 0 1)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ y, ‖F y - G y‖ ∂(gaussianReal 0 1) := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : ℝ, ε ∂(gaussianReal 0 1) := by
        refine integral_mono (hF_gauss_int.sub hG_gauss_int).norm (integrable_const ε) fun y => ?_
        rw [Real.norm_eq_abs, abs_sub_comm]
        exact abs_smoothF_sub_le hF hε y
      _ = ε := by simp
  have h_eq_hW : ∫ ω, h (W ω) ∂μ = (∫ ω, G (W ω) ∂μ) - mG := by
    have heq : (fun ω => h (W ω)) = fun ω => G (W ω) - mG := rfl
    rw [heq, integral_sub hGW_int (integrable_const mG), integral_const]
    simp
  have h_eq1 : (∫ ω, F (W ω) ∂μ) - (∫ y, F y ∂(gaussianReal 0 1)) =
      (∫ ω, (F (W ω) - G (W ω)) ∂μ) + (∫ ω, h (W ω) ∂μ) - (∫ y, F y ∂(gaussianReal 0 1) - mG) := by
    rw [integral_sub hFW_int hGW_int, h_eq_hW]
    ring
  rw [h_eq1]
  have htri1 : |(∫ ω, (F (W ω) - G (W ω)) ∂μ) + (∫ ω, h (W ω) ∂μ) -
      (∫ y, F y ∂(gaussianReal 0 1) - mG)| ≤
      |∫ ω, (F (W ω) - G (W ω)) ∂μ| + |∫ ω, h (W ω) ∂μ| +
        |∫ y, F y ∂(gaussianReal 0 1) - mG| := by
    calc |(∫ ω, (F (W ω) - G (W ω)) ∂μ) + (∫ ω, h (W ω) ∂μ) - (∫ y, F y ∂(gaussianReal 0 1) - mG)|
        ≤ |(∫ ω, (F (W ω) - G (W ω)) ∂μ) + (∫ ω, h (W ω) ∂μ)| + |∫ y, F y ∂(gaussianReal 0 1) - mG| :=
          abs_sub _ _
      _ ≤ _ := by gcongr; exact abs_add_le _ _
  linarith [show ε + ε = δ by dsimp [ε]; ring]
