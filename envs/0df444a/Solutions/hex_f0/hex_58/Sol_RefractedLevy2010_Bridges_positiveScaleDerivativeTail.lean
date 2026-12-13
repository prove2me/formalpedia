-- Prove2me | solution 1 for RefractedLevy2010.Bridges.positiveScaleDerivativeTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:20:19.293986+00:00
-- url     : https://prove2.me/submissions/a4521400-3dd7-450d-bfd2-db261abe8f11

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_e0.hex_d6.Thm_RefractedLevy2010_Bridges_scaleAbsolutelyContinuous
import Theorems.hex_11.hex_24.Thm_RefractedLevy2010_Bridges_classicalScaleGlobalShape

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q b r : ℝ) (hq : 0 ≤ q) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hInc : ∃ x > b, W b < W x)
    (hI : IntegrableOn (fun z => Real.exp (-r*z)*deriv W z) (Ioi b)) :
    0 < tailLaplace (deriv W) r b := by
  obtain ⟨a,ha,hA⟩ := hInc
  have hAC := Bridges.scaleAbsolutelyContinuous X hX q hq W hW b a hb ha.le
  obtain ⟨_,hWmon,_⟩ := Bridges.classicalScaleGlobalShape W hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1
  let f (z : ℝ) := Real.exp (-r*z)*deriv W z
  have hFn (z : ℝ) : 0 ≤ f z := mul_nonneg (Real.exp_pos _).le hWmon.deriv_nonneg
  have hBound : 0 < ∫ z in Ioc b a, f z := by
    have hL : (∫ z in Ioc b a, Real.exp (-r*a)*deriv W z) =
      Real.exp (-r*a)*(W a-W b) := by
      rw [integral_const_mul,← intervalIntegral.integral_of_le ha.le,hAC.integral_deriv_eq_sub]
    have hle : (∫ z in Ioc b a, Real.exp (-r*a)*deriv W z) ≤ ∫ z in Ioc b a,f z := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun z => mul_nonneg (Real.exp_pos _).le
        hWmon.deriv_nonneg) (hI.mono_set Ioc_subset_Ioi_self) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume)] with z hz
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hz.2 (neg_nonpos.mpr hr))) hWmon.deriv_nonneg
    exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) (sub_pos.mpr hA)) (hL ▸ hle)
  exact hBound.trans_le (setIntegral_mono_set hI (Eventually.of_forall hFn)
    (Eventually.of_forall (Ioc_subset_Ioi_self : Ioc b a ⊆ Ioi b)))
