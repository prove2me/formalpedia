-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.subcritical_limit_profile_at_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T16:17:11.812713+00:00
-- url     : https://prove2.me/submissions/14ec3736-fab1-49a4-bd31-45d2efeb7478

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_e0.hex_57.Thm_Kyprianou_Ch10_Grey_positive_laplace_kernel_continuous
import Theorems.hex_96.hex_f4.Thm_Kyprianou_Ch10_Grey_upper_cutoff_finite_integral_vanishes

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution (T : Mechanism.Parameters) (ρ : ℝ) (hρ : 0 < ρ)
    (hk : T.killing = 0) (hr : HasRightSlope (Mechanism.psi T) (ρ : EReal))
    (hMeas : Measurable (Mechanism.psi T))
    (hI : ∃ a : Time, 0 < a ∧
      (∫⁻ s in Ioc (0 : ℝ) (a : ℝ),
        ENNReal.ofReal (1/(ρ*s)-1/Mechanism.psi T s.toNNReal) ∂volume) < ⊤) :
    Tendsto (fun θ : Time => ENNReal.ofReal (ρ*(θ : ℝ)/Mechanism.psi T θ) *
      expNegMass 1 (ENNReal.ofReal ρ *
        ∫⁻ s in Ioc (0 : ℝ) (θ : ℝ),
          ENNReal.ofReal (1/(ρ*s)-1/Mechanism.psi T s.toNNReal) ∂volume))
      (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
  let R := fun s : ℝ => ENNReal.ofReal (1/(ρ*s)-1/Mechanism.psi T s.toNNReal)
  have hRm : Measurable R := by
    have hm : Measurable (fun s : ℝ => Mechanism.psi T s.toNNReal) :=
      hMeas.comp continuous_real_toNNReal.measurable
    unfold R
    exact ENNReal.continuous_ofReal.measurable.comp ((measurable_const.div
      (measurable_const.mul measurable_id)).sub (measurable_const.div hm))
  obtain ⟨a,ha,hA⟩ := hI
  have hJ := Kyprianou.Ch10.Grey.upper_cutoff_finite_integral_vanishes R hRm (a : ℝ)
    (show 0 < (a : ℝ) by exact_mod_cast ha) hA
  have hc : Tendsto (fun θ : Time => (θ : ℝ)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa using (NNReal.continuous_coe.continuousAt (x := (0 : Time))).tendsto.mono_left
      (nhdsWithin_le_nhds : nhdsWithin (0 : Time) (Ioi 0) ≤ nhds 0)
  have hS : Tendsto (fun θ : Time => Mechanism.psi T θ / (θ : ℝ)) (nhdsWithin 0 (Ioi 0)) (nhds ρ) := by
    have hz : Mechanism.psi T 0 = 0 := by simp [Mechanism.psi,Mechanism.jumpIntegrand,hk]
    apply EReal.tendsto_coe.mp
    simpa only [HasRightSlope,hz,EReal.coe_zero,sub_zero,EReal.coe_div] using hr
  have hP : Tendsto (fun θ : Time => ENNReal.ofReal (ρ*(θ : ℝ)/Mechanism.psi T θ))
      (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have H : Tendsto (fun θ : Time => (ρ : ℝ)/(Mechanism.psi T θ / (θ : ℝ)))
        (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      have hConst : Tendsto (fun _ : Time => ρ) (nhdsWithin 0 (Ioi 0)) (nhds ρ) := tendsto_const_nhds
      have hh := hConst.div hS hρ.ne'
      change Tendsto (fun θ : Time => ρ / (Mechanism.psi T θ / (θ : ℝ))) _ _ at hh
      simpa [hρ.ne'] using hh
    have J := ENNReal.continuous_ofReal.continuousAt.tendsto.comp H
    simpa only [Function.comp_def,div_div_eq_mul_div,ENNReal.ofReal_one] using J
  have hB : Tendsto (fun θ : Time => ENNReal.ofReal ρ * ∫⁻ s in Ioc (0 : ℝ) (θ : ℝ), R s ∂volume)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have H := ENNReal.Tendsto.const_mul (hJ.comp hc) (Or.inr (show ENNReal.ofReal ρ ≠ ⊤ from ENNReal.ofReal_ne_top))
    simpa only [Function.comp_def,mul_zero] using H
  have hExp : Tendsto (fun θ : Time => expNegMass 1 (ENNReal.ofReal ρ *
        ∫⁻ s in Ioc (0 : ℝ) (θ : ℝ), R s ∂volume)) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    simpa [Function.comp_def,expNegMass] using
      (Kyprianou.Ch10.Grey.positive_laplace_kernel_continuous 1 zero_lt_one).1.continuousAt.tendsto.comp hB
  simpa [R] using ENNReal.Tendsto.mul hP (Or.inl one_ne_zero) hExp (Or.inl one_ne_zero)
