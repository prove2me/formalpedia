-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.causal_primitive_c1_data
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:50:52.231084+00:00
-- url     : https://prove2.me/submissions/edf54ecd-7037-43f9-8cdc-261497a06c2f

import Theorems.hex_2b.hex_62.Thm_LoeffenRenaud2010_Bridges_positive_c1_compact_lipschitz
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (hM : Monotone f) (h0 : ∀ t, 0 ≤ f t)
    (hN : ∀ t < 0, f t = 0) (hC : ContDiffOn ℝ 1 f (Ioi 0)) :
    let I := LoeffenRenaud2010.integratedScale f
    Monotone I ∧ (∀ t, 0 ≤ I t) ∧ (∀ t < 0, I t = 0) ∧
      Continuous I ∧ ContDiffOn ℝ 2 I (Ioi 0) ∧ LoeffenRenaud2010.LocallyLipschitzDerivative I := by
  let I := LoeffenRenaud2010.integratedScale f
  have hI : Continuous I :=
    intervalIntegral.continuous_primitive (fun _ _ => hM.intervalIntegrable) 0
  have hN' (v : ℝ) (hv : v ≤ 0) : I v = 0 := by
    change (∫ y in (0 : ℝ)..v, f y) = 0
    rw [intervalIntegral.integral_of_ge hv,integral_Ioc_eq_integral_Ioo]
    have H : (∫ y in Ioo v (0 : ℝ), f y) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero (fun y hy => hN y hy.2)
    rw [H,neg_zero]
  have hM' : Monotone I := by
    intro u v huv
    have H := intervalIntegral.integral_add_adjacent_intervals
      (hM.intervalIntegrable (μ := volume) (a := 0) (b := u))
      (hM.intervalIntegrable (μ := volume) (a := u) (b := v))
    change I u+(∫ t in u..v,f t)=I v at H
    linarith [intervalIntegral.integral_nonneg_of_forall (μ := volume) huv h0]
  have hD (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : HasDerivAt I (f t) t :=
    intervalIntegral.integral_hasDerivAt_right hM.intervalIntegrable
      hM.measurable.stronglyMeasurable.stronglyMeasurableAtFilter
      ((hC.continuousOn t ht).continuousAt (Ioi_mem_nhds ht))
  refine ⟨hM',fun t => ?_,fun t ht => hN' t ht.le,hI,?_,?_⟩
  · change 0 ≤ I t
    by_cases ht : 0 ≤ t
    · have h := hM' ht
      rwa [hN' 0 le_rfl] at h
    · rw [hN' t (le_of_not_ge ht)]
  · change ContDiffOn ℝ (1+1) I (Ioi 0)
    rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun t ht => (hD t ht).differentiableAt.differentiableWithinAt,by norm_num,?_⟩
    exact hC.congr (fun t ht => (hD t ht).deriv)
  · intro a b ha hab
    obtain ⟨C,hC0,hCL⟩ := LoeffenRenaud2010.Bridges.positive_c1_compact_lipschitz f hC a b ha
    refine ⟨C,hC0,fun u hu v hv => ?_⟩
    rw [(hD u (ha.trans_le hu.1)).deriv,(hD v (ha.trans_le hv.1)).deriv]
    exact hCL u hu v hv
