-- Prove2me | solution 1 for Noba2021.Bridges.negativeLaplaceJumpIntegrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:29:55.659178+00:00
-- url     : https://prove2.me/submissions/dd1b4922-d284-403e-b180-697af23ee4ec

import Theorems.hex_00.hex_bc.Thm_Noba2021_Bridges_restrictedLevyMeasureCutoff
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (ν : Measure ℝ) (hν : IsLevyMeasure ν) (hneg : ν (Ioi 0)=0)
    (θ : ℝ) (hθ : 0≤θ) :
    Integrable (fun z => Real.exp (θ*z)-1-(if |z|<1 then θ*z else 0)) ν := by
  let g (z : ℝ) := Real.exp (θ*z)-1-(if |z|<1 then θ*z else 0)
  let S := {z : ℝ | |z|<1}
  have gm : Measurable g := by
    unfold g
    exact ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).sub
      measurable_const).sub ((measurable_const.mul measurable_id).ite
        (measurableSet_lt measurable_abs measurable_const) measurable_const)
  obtain ⟨hl,hs⟩ := Noba2021.Bridges.restrictedLevyMeasureCutoff ν hν 1 le_rfl
  have gneg : ∀ᵐ z ∂ν, z≤0 := by
    rw [ae_iff]
    simpa only [not_le,Ioi] using hneg
  have hSmall : IntegrableOn g S ν := by
    refine ((hs.2.abs).const_mul (3*θ^2)).mono' gm.aestronglyMeasurable ?_
    have hMeas : MeasurableSet S := measurableSet_lt measurable_abs measurable_const
    filter_upwards [ae_restrict_mem hMeas,ae_mono Measure.restrict_le_self gneg] with z hz hzn
    have H : θ*z≤0 := mul_nonpos_of_nonneg_of_nonpos hθ hzn
    have hE : Real.exp (θ*z)≤1 := Real.exp_le_one_iff.mpr H
    have hC : |Real.exp (θ*z)-1-θ*z|≤3*(θ*z)^2 := by
      by_cases hh : |θ*z|≤1
      · exact (Real.abs_exp_sub_one_sub_id_le hh).trans (by nlinarith [sq_nonneg (θ*z)])
      · have hk : 1≤|θ*z| := (lt_of_not_ge hh).le
        have hK := abs_sub (Real.exp (θ*z)-1) (θ*z)
        rw [abs_of_nonpos (sub_nonpos.mpr hE)] at hK
        have ha : |θ*z|≤(θ*z)^2 := by rw [← sq_abs]; nlinarith
        have hb : 1≤(θ*z)^2 := by rw [← sq_abs]; nlinarith
        linarith [Real.exp_pos (θ*z)]
    change |z|<1 at hz
    change ‖g z‖≤(3*θ^2)*|z^2|
    rw [Real.norm_eq_abs,show g z=Real.exp (θ*z)-1-θ*z by simp [g,hz],abs_of_nonneg (sq_nonneg z)]
    exact hC.trans_eq (by ring)
  have hc : Sᶜ = {z : ℝ | 1≤|z|} := by ext z; simp [S,not_lt]
  haveI : IsFiniteMeasure (ν.restrict Sᶜ) := ⟨by rw [Measure.restrict_apply_univ,hc]; exact hν.measure_setOf_abs_ge_lt_top (by norm_num)⟩
  have hBig : IntegrableOn g Sᶜ ν := by
    apply Integrable.of_bound gm.aestronglyMeasurable 1
    have hSm : MeasurableSet S := measurableSet_lt measurable_abs measurable_const
    filter_upwards [ae_restrict_mem hSm.compl,ae_mono Measure.restrict_le_self gneg] with z hz hzn
    change ¬|z|<1 at hz
    have H : Real.exp (θ*z)≤1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hθ hzn)
    rw [Real.norm_eq_abs,show g z=Real.exp (θ*z)-1 by simp [g,hz],abs_of_nonpos (sub_nonpos.mpr H)]
    linarith [Real.exp_pos (θ*z)]
  rw [← integrableOn_univ,← union_compl_self S]
  exact hSmall.union hBig
