-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.scale_compact_tilt_regularity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:54:42.536692+00:00
-- url     : https://prove2.me/submissions/9074158d-560d-4edb-819b-f4e28ab0c943

import Theorems.hex_43.hex_28.Thm_Kyprianou_Ch08_StageB_weighted_negative_tilt_analytic
import Theorems.hex_13.hex_10.Thm_Kyprianou_Ch08_StageB_nonnegativeTiltNegativeSupportContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit false
open Set Filter Topology MeasureTheory Kyprianou.Ch08.StageB

/-- Compactly supported scale weighting; the unweighted integration is still
    over the actual compact spatial interval, including at tilt zero. -/
theorem solution (W : ℝ → ℝ) (x : ℝ) (hx : 0 ≤ x)
    (hM : Measurable W) (hN : 0 ≤ W) (hC : ContinuousOn W (Icc 0 x)) :
    let J := fun c : ℝ => ∫ y in (0 : ℝ)..x, Real.exp (-c*y)*W y
    AnalyticOnNhd ℝ J (Ioi 0) ∧ ContinuousOn J (Ici 0) := by
  intro J
  let ν := volume.restrict (Icc (0 : ℝ) x)
  let f := fun y : ℝ => -y
  have hf : Measurable f := measurable_id.neg
  have hfn : ∀ᵐ y ∂ν, f y ≤ 0 :=
    (ae_restrict_mem measurableSet_Icc).mono fun y hy => neg_nonpos.mpr hy.1
  have hWI : Integrable W ν := hC.integrableOn_compact isCompact_Icc
  have he (c : ℝ) : (∫ y, W y * Real.exp (c*f y) ∂ν) = J c := by
    change (∫ y in Icc (0:ℝ) x, W y * Real.exp (c * -y)) =
      ∫ y in (0:ℝ)..x, Real.exp (-c*y)*W y
    rw [intervalIntegral.integral_of_le hx, ← integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_fun measurableSet_Icc
    intro y hy
    change W y * Real.exp (c * -y) = Real.exp (-c*y) * W y
    rw [mul_comm (W y), mul_neg, neg_mul]
  exact ⟨by simpa only [he] using weighted_negative_tilt_analytic ν W f hM hN hWI hf.aemeasurable hfn,
    by simpa only [he] using nonnegativeTiltNegativeSupportContinuous ν f W hf hM hfn (ae_of_all ν hN) hWI⟩
