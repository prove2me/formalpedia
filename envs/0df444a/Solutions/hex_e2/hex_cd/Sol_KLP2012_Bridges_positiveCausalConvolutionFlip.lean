-- Prove2me | solution 1 for KLP2012.Bridges.positiveCausalConvolutionFlip
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:52:13.840551+00:00
-- url     : https://prove2.me/submissions/0c6348ea-a595-47e6-932b-ceadd7842151

import Mathlib
open MeasureTheory Set Filter
noncomputable section

theorem solution (K F : ℝ → ℝ) (hK : ∀ x<0,K x=0) (hF : ∀ x<0,F x=0) (t : ℝ) :
    (∫ z in Ioi (0:ℝ),K z*F (t-z)) = ∫ z in Ioi (0:ℝ),F z*K (t-z) := by
  by_cases h : 0≤t
  · have cut (A B : ℝ → ℝ) (hB : ∀ x<0,B x=0) :
        (∫ z in Ioi (0:ℝ),A z*B (t-z)) = ∫ z in (0:ℝ)..t,A z*B (t-z) := by
      rw [intervalIntegral.integral_of_le h]
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      intro z hz
      have htz : t<z := lt_of_not_ge (fun H=>hz.2 ⟨hz.1,H⟩)
      rw [hB _ (sub_neg.mpr htz),mul_zero]
    rw [cut K F hF,cut F K hK]
    let A (z : ℝ) := F z*K (t-z)
    have hE : (fun z=>K z*F (t-z))=fun z=>A (t-z) := by
      funext z
      simp [A,mul_comm]
    rw [hE,intervalIntegral.integral_comp_sub_left,sub_self,sub_zero]
  · have h' : t<0 := lt_of_not_ge h
    have hz (A B : ℝ → ℝ) (hB : ∀ x<0,B x=0) : (∫ z in Ioi (0:ℝ),A z*B (t-z))=0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with z hz
      change A z*B (t-z)=0
      rw [hB _ (by linarith [mem_Ioi.mp hz]),mul_zero]
    rw [hz K F hF,hz F K hK]
