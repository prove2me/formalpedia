-- Prove2me | solution 1 for IncentInfoAcq.cutoff_truthful
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:40:23.768641+00:00
-- url     : https://prove2.me/submissions/3b6274c3-29c5-4d8c-9490-585f845a35e9

import Mathlib
import Definitions.hex_df.hex_cb.Def_IncentInfoAcq_ExpectedTransfer


open IncentInfoAcq MeasureTheory Set Filter Topology

private lemma cdf_deriv (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (x : ℝ) :
    HasDerivAt (cdf ϕ) (ϕ x) x := by
  have hc := hϕ.1.continuous
  have hi := hϕ.2.2.1
  have h := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const (cdf ϕ 0)
  apply h.congr_of_eventuallyEq
  filter_upwards with y
  rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
  exact (sub_add_cancel _ _).symm

theorem solution (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (d lam : ℝ) (hd : 0 ≤ d)
    (hlam : 0 ≤ lam) :
    IsTruthful ϕ lam (cutoff d) ∧ E ϕ lam (cutoff d) = 2 * cdf ϕ (lam * d) - 1 := by
  obtain ⟨hc,hn,hi,hmass,he,hm⟩ := hϕ
  let F := fun b => reportPayoff ϕ lam (cutoff d) b
  have hF (b : ℝ) : F b = cdf ϕ (lam * (b+d)) - cdf ϕ (lam * (b-d)) := by
    have hcut : (fun x => cutoff d (x-b) * sigDens ϕ x 0 lam) =
        (Icc (b-d) (b+d)).indicator (fun x => lam * ϕ (lam*x)) := by
      funext x
      have hiff : |x-b| ≤ d ↔ x ∈ Icc (b-d) (b+d) := by rw [abs_le, mem_Icc]; constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
      simp only [cutoff, sigDens, sub_zero, hiff, indicator, ite_mul, one_mul, zero_mul]
    unfold F reportPayoff cdf
    rw [hcut, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (show b-d ≤ b+d by linarith),
      intervalIntegral.integral_const_mul, ← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_left,
      intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
  have hder (b : ℝ) : HasDerivAt F (ϕ (lam * (b+d)) * lam - ϕ (lam * (b-d)) * lam) b := by
    rw [funext hF]
    have h := ((cdf_deriv ϕ ⟨hc,hn,hi,hmass,he,hm⟩ (lam * (b+d))).comp b
      (((hasDerivAt_id' b).add_const d).const_mul lam)).sub
      ((cdf_deriv ϕ ⟨hc,hn,hi,hmass,he,hm⟩ (lam * (b-d))).comp b
        (((hasDerivAt_id' b).sub_const d).const_mul lam))
    simp only [mul_one] at h
    exact h
  have hdiff : Differentiable ℝ F := fun b => (hder b).differentiableAt
  have hcmp {x y : ℝ} (h : |x| ≤ |y|) : ϕ (lam*y) * lam ≤ ϕ (lam*x) * lam := by
    have ha (z : ℝ) : ϕ (lam*|z|) = ϕ (lam*z) := by
      rcases le_total 0 z with hz|hz
      · rw [abs_of_nonneg hz]
      · rw [abs_of_nonpos hz, mul_neg, he]
    rw [← ha y, ← ha x]
    exact mul_le_mul_of_nonneg_right (hm (mul_nonneg hlam (abs_nonneg _))
      (mul_nonneg hlam (abs_nonneg _)) (mul_le_mul_of_nonneg_left h hlam)) hlam
  have htruth : IsTruthful ϕ lam (cutoff d) := by
    intro b
    rcases le_total b 0 with hb|hb
    · have hm' : MonotoneOn F (Iic 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Iic _) hdiff.continuous.continuousOn hdiff.differentiableOn
        intro z hz
        have hz' := mem_Iic.mp (interior_subset hz)
        rw [(hder z).deriv, sub_nonneg]
        apply hcmp
        rw [abs_of_nonpos (show z-d ≤ 0 by linarith), abs_le]
        constructor <;> linarith
      exact hm' hb (by simp) hb
    · have ha' : AntitoneOn F (Ici 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ici _) hdiff.continuous.continuousOn hdiff.differentiableOn
        intro z hz
        have hz' := mem_Ici.mp (interior_subset hz)
        rw [(hder z).deriv, sub_nonpos]
        apply hcmp
        rw [abs_of_nonneg (show 0 ≤ z+d by linarith), abs_le]
        constructor <;> linarith
      exact ha' (by simp) hb hb
  refine ⟨htruth, ?_⟩
  have hf : E ϕ lam (cutoff d) = F 0 := by
    unfold E
    split
    · exact IsGreatest.csSup_eq ⟨⟨0,rfl⟩, by rintro _ ⟨b,rfl⟩; exact htruth b⟩
    · have hz : lam = 0 := by linarith
      simp [F, reportPayoff, sigDens, hz]
  rw [hf, hF, zero_add, zero_sub, mul_neg]
  have hr := integral_comp_neg_Ioi (lam*d) ϕ
  simp only [he] at hr
  unfold cdf
  rw [← hr]
  linarith [intervalIntegral.integral_Iic_add_Ioi (b := lam*d) hi.integrableOn hi.integrableOn]
