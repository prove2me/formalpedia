-- Prove2me | Theorems.hex_14.hex_e5.Thm_Noba2018_Periodic_Bridges_cmScaleKernelMassBounds
-- name    : Noba2018.Periodic.Bridges.cmScaleKernelMassBounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:42:30.108009+00:00
-- url     : https://prove2.me/theorems/14e58fb1-4a93-5c3e-82d1-0da3704b2f9f
-- title:
--   Bounds on the Discounted High-Rate Kernel Mass from the Scale Mixture
-- statement:
--   Use the exact finite reciprocal moment of the positive mixture to bound the translated kernel mass at every nonnegative reserve.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_4f.hex_3a.Thm_Noba2018_Periodic_shiftedMixtureFubini
import Theorems.hex_d7.hex_69.Thm_Noba2018_Periodic_exponentialPrimitive
import Theorems.hex_e6.hex_fb.Thm_Noba2018_Periodic_cmScaleMixture
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

private theorem mixtureScalePrimitive (μ : Measure ℝ) [IsFiniteMeasure μ] (V : ℝ → ℝ)
    (A θ k : ℝ) (hθ : θ ≠ 0) (hk : 0 ≤ k)
    (hV : ∀ s > 0, V s = A*Real.exp (θ*s) -
      ∫ t in Ioi (0 : ℝ), Real.exp (-s*t) ∂μ)
    (hInv : IntegrableOn (fun t : ℝ => t⁻¹) (Ioi 0) μ) :
    (∫ s in (0 : ℝ)..k, V s) = A*(Real.exp (θ*k)-1)/θ -
      (∫ t in Ioi (0 : ℝ), t⁻¹ ∂μ) +
      (∫ t in Ioi (0 : ℝ), Real.exp (-k*t)*t⁻¹ ∂μ) := by
  let ν := μ.restrict (Ioi (0 : ℝ))
  have hν : ∀ᵐ t ∂ν, 0 < t := ae_restrict_mem measurableSet_Ioi
  let M (s : ℝ) := ∫ t, Real.exp (-s*t) ∂ν
  let Q (s : ℝ) := A*Real.exp (θ*s)
  obtain ⟨_,hSwap,hMI'⟩ :=
    shiftedMixtureFubini μ (fun _ => 1) measurable_const k k hk le_rfl (intervalIntegrable_const)
  have hMI : IntervalIntegrable M volume 0 k := by
    have H : IntervalIntegrable (fun s => M (k-s)) volume 0 k := by
      simpa only [M,ν,one_mul] using hMI'
    simpa only [sub_self,sub_zero,sub_sub_cancel] using (H.comp_sub_left k).symm
  have hSwap' : (∫ s in (0 : ℝ)..k, M s) =
      ∫ t, Real.exp (-t*k)*(∫ s in (0 : ℝ)..k, Real.exp (s*t)) ∂ν := by
    have H : (∫ s in (0 : ℝ)..k, M (k-s)) =
        ∫ t, Real.exp (-t*k)*(∫ s in (0 : ℝ)..k, Real.exp (s*t)) ∂ν := by
      simpa only [M,ν,one_mul,mul_one] using hSwap
    have hR := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := k) M k
    simpa only [sub_self,sub_zero,hR] using H
  have hM : (∫ s in (0 : ℝ)..k, M s) =
      (∫ t, t⁻¹ ∂ν) - (∫ t, Real.exp (-k*t)*t⁻¹ ∂ν) := by
    have hI : Integrable (fun t : ℝ => Real.exp (-k*t)*t⁻¹) ν := by
      refine hInv.mono' (by fun_prop) ?_
      filter_upwards [hν] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr ht.le))]
      exact mul_le_of_le_one_left (inv_nonneg.mpr ht.le)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) ht.le))
    rw [hSwap',← integral_sub hInv hI]
    apply integral_congr_ae
    filter_upwards [hν] with t ht
    have hh : (∫ s in (0 : ℝ)..k, Real.exp (s*t)) = (Real.exp (t*k)-1)/t := by
      simp_rw [mul_comm _ t]
      exact exponentialPrimitive t k ht.ne'
    rw [hh]
    have hex : Real.exp (-t*k)*Real.exp (t*k) = 1 := by rw [← Real.exp_add]; simp
    calc
      _ = Real.exp (-t*k)*Real.exp (t*k)*t⁻¹-Real.exp (-t*k)*t⁻¹ := by
        rw [div_eq_mul_inv]
        ring
      _ = _ := by rw [hex,one_mul,show -t*k = -k*t by ring]
  have hQ : IntervalIntegrable Q volume 0 k := (by unfold Q; fun_prop : Continuous Q).intervalIntegrable 0 k
  have he : (∫ s in (0 : ℝ)..k, V s) = ∫ s in (0 : ℝ)..k, Q s-M s := by
    rw [intervalIntegral.integral_of_le hk,intervalIntegral.integral_of_le hk]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := k))] with s hs
    exact hV s hs.1
  rw [he,intervalIntegral.integral_sub hQ hMI,hM]
  unfold Q
  rw [intervalIntegral.integral_const_mul,exponentialPrimitive θ k hθ]
  ring

theorem Noba2018.Periodic.Bridges.cmScaleKernelMassBounds {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (V : ℝ → ℝ) (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L) (x : ℝ) (hx : 0 ≤ x) :
    let θ := phi L (q+r)
    r*(V 0/θ) ≤ r*(V x/θ-Wbar V x) ∧ r*(V x/θ-Wbar V x) ≤ r/(q+r) := by sorry
