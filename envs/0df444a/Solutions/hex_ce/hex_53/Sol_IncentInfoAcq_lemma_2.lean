-- Prove2me | solution 1 for IncentInfoAcq.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:41:20.18233+00:00
-- url     : https://prove2.me/submissions/355e8c19-9bef-406b-a99d-8fbc18199600

import Mathlib
import Definitions.hex_df.hex_cb.Def_IncentInfoAcq_ExpectedTransfer
import Definitions.hex_58.hex_7d.Def_IncentInfoAcq_Elasticity

import Theorems.hex_c1.hex_74.Thm_IncentInfoAcq_cutoff_truthful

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

theorem solution (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (lam d : ℝ) (hlam : 0 < lam) (hd : 0 < d)
    (hpos : 0 < ϕ (lam * d)) :
    E ϕ lam (cutoff d) = 2 * cdf ϕ (lam * d) - 1 ∧
      (∀ d' : ℝ, 0 < d' → HasDerivAt (fun μ => E ϕ μ (cutoff d')) (2 * d' * ϕ (lam * d')) lam) ∧
      HasDerivAt (fun d' => deriv (fun μ => E ϕ μ (cutoff d')) lam)
        (2 * ϕ (lam * d) * (1 - etaReal ϕ (lam * d))) d ∧
      (0 ≤ 2 * ϕ (lam * d) * (1 - etaReal ϕ (lam * d)) ↔ eta ϕ (lam * d) ≤ 1) := by
  have hprime (r : ℝ) (hr : 0 < r) : HasDerivAt (fun μ => E ϕ μ (cutoff r)) (2 * r * ϕ (lam*r)) lam := by
    have h := (((cdf_deriv ϕ hϕ (lam*r)).comp lam ((hasDerivAt_id' lam).mul_const r)).const_mul 2).sub_const 1
    rw [show 2 * r * ϕ (lam*r) = 2 * (ϕ (lam*r) * (1*r)) by ring]
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hlam] with μ hμ
    exact (cutoff_truthful ϕ hϕ r μ hr.le (le_of_lt hμ)).2
  refine ⟨(cutoff_truthful ϕ hϕ d lam hd.le hlam.le).2, hprime, ?_, ?_⟩
  · have h := ((hasDerivAt_id' d).const_mul 2).mul
      (((hϕ.1.differentiable one_ne_zero) (lam*d)).hasDerivAt.comp d ((hasDerivAt_id' d).const_mul lam))
    rw [show 2 * ϕ (lam*d) * (1 - etaReal ϕ (lam*d)) =
      2 * 1 * ϕ (lam*d) + 2*d * (deriv ϕ (lam*d) * (lam*1)) by unfold etaReal; field_simp; ring]
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hd] with r hr
    exact (hprime r hr).deriv
  · rw [eta, if_neg hpos.ne', ← EReal.coe_one, EReal.coe_le_coe_iff,
      mul_nonneg_iff_of_pos_left (by positivity), sub_nonneg]
