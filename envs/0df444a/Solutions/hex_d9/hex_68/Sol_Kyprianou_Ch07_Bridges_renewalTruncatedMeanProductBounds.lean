-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.renewalTruncatedMeanProductBounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:57:50.02481+00:00
-- url     : https://prove2.me/submissions/001e097a-1e44-48f7-a57c-82b2bc8e4f21

import Theorems.hex_b3.hex_73.Thm_Kyprianou_Ch07_Bridges_renewalTruncatedStoppedSumBounds
import Theorems.hex_c3.hex_e7.Thm_Kyprianou_Ch05_renewalEpochPairLawV1
import Theorems.hex_47.hex_19.Thm_Kyprianou_Ch05_renewalEpochNonnegativeMonotoneAE
import Definitions.hex_c0.hex_c9.Def_Kyprianou_Ch05_RenewalEpochProcess
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (Z : Nat → Omega → Real) (F : Measure Real)
    (hR : IsRenewalEpochProcess P Z F)
    (hDiv : ∀ᵐ w ∂P, Tendsto (fun n : Nat => renewalEpoch Z n w) atTop atTop)
    (t : Real) (ht : 0<t) :
    let m := ∫⁻ z, ENNReal.ofReal (min z t) ∂F
    let U := renewalMeasure F (Icc 0 t)
    ENNReal.ofReal t ≤ m*U ∧ m*U ≤ ENNReal.ofReal (2*t) := by
  classical
  dsimp only
  let m := ∫⁻ z, ENNReal.ofReal (min z t) ∂F
  let f (n : Nat) (w : Omega) :=
    (Icc 0 t).indicator (fun _ : Real => (1:ENNReal)) (renewalEpoch Z n w) *
      ENNReal.ofReal (min (Z n w) t)
  let g (z : Real) := ENNReal.ofReal (min z t)
  let a (s : Real) := (Icc 0 t).indicator (fun _ : Real => (1:ENNReal)) s
  have ha : Measurable a := measurable_const.indicator measurableSet_Icc
  have hg : Measurable g := ENNReal.measurable_ofReal.comp (measurable_id.min measurable_const)
  have hS (n : Nat) : Measurable (renewalEpoch Z n) := by
    unfold renewalEpoch
    exact Finset.measurable_fun_sum _ fun i _ => hR.1 i
  have hf (n : Nat) : Measurable (f n) :=
    (ha.comp (hS n)).mul (hg.comp (hR.1 n))
  have hF : IsProbabilityMeasure F := by
    rw [← hR.2.1 0]
    exact Measure.isProbabilityMeasure_map (hR.1 0).aemeasurable
  letI := hF
  have hFact (n : Nat) : (∫⁻ w,f n w ∂P)=
      renewalConvolutionPower F n (Icc 0 t)*m := by
    have hmPair : Measurable (fun w => (renewalEpoch Z n w,Z n w)) :=
      (hS n).prodMk (hR.1 n)
    have hprod : Measurable (fun p : Real×Real => a p.1*g p.2) :=
      (ha.comp measurable_fst).mul (hg.comp measurable_snd)
    change (∫⁻ w,a (renewalEpoch Z n w)*g (Z n w) ∂P)=_
    rw [← lintegral_map hprod hmPair,renewalEpochPairLawV1 P Z F hR n,
      lintegral_prod_mul ha.aemeasurable hg.aemeasurable]
    change (∫⁻ s,a s ∂renewalConvolutionPower F n)*m=_
    simp [a,lintegral_indicator measurableSet_Icc,lintegral_const]
  have hPath : ∀ᵐ w ∂P, ENNReal.ofReal t≤∑' n,f n w ∧
      (∑' n,f n w)≤ENNReal.ofReal (2*t) := by
    filter_upwards [renewalEpochNonnegativeMonotoneAE P Z F hR,hDiv] with w hw hD
    have hdet := Kyprianou.Ch07.Bridges.renewalTruncatedStoppedSumBounds
      (fun n => Z n w) hw.1 t ht
    let C (N : Nat) := ∑ k ∈ Finset.range N,
      if renewalEpoch Z k w≤t then min (Z k w) t else 0
    have hC (N : Nat) : (∑ k ∈ Finset.range N,f k w)=ENNReal.ofReal (C N) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by
        split_ifs
        · exact le_min (hw.1 i) ht.le
        · exact le_rfl)]
      apply Finset.sum_congr rfl
      intro i hi
      have hs : 0≤renewalEpoch Z i w := by
        unfold renewalEpoch
        exact Finset.sum_nonneg fun k _ => hw.1 k
      by_cases h : renewalEpoch Z i w≤t
      · simp [f,C,indicator_of_mem (show renewalEpoch Z i w∈Icc 0 t from ⟨hs,h⟩),h]
      · simp [f,C,indicator_of_notMem (show renewalEpoch Z i w∉Icc 0 t from fun hh => h hh.2),h]
    rw [ENNReal.tsum_eq_iSup_nat]
    constructor
    · obtain ⟨N,hN⟩ := eventually_atTop.1 (tendsto_atTop.1 hD t)
      apply le_trans _ (le_iSup (fun n : Nat => ∑ k ∈ Finset.range n,f k w) N)
      rw [hC]
      apply ENNReal.ofReal_le_ofReal
      have hh := (hdet N).1
      change min (renewalEpoch Z N w) t≤C N at hh
      rwa [min_eq_right (hN N le_rfl)] at hh
    · apply iSup_le
      intro N
      rw [hC]
      apply ENNReal.ofReal_le_ofReal
      exact (hdet N).2.1
  have hInt : (∫⁻ w,∑' n,f n w ∂P)=m*renewalMeasure F (Icc 0 t) := by
    rw [lintegral_tsum (fun n => (hf n).aemeasurable)]
    simp_rw [hFact]
    rw [ENNReal.tsum_mul_right,mul_comm]
    congr 1
    unfold renewalMeasure
    rw [Measure.sum_apply _ measurableSet_Icc]
  have hLower : ENNReal.ofReal t ≤ ∫⁻ w,∑' n,f n w ∂P := by
    calc
      _ = ∫⁻ _ : Omega, ENNReal.ofReal t ∂P := by simp
      _ ≤ _ := lintegral_mono_ae (hPath.mono fun _ hw => hw.1)
  have hUpper : (∫⁻ w,∑' n,f n w ∂P)≤ENNReal.ofReal (2*t) := by
    calc
      _ ≤ ∫⁻ _ : Omega, ENNReal.ofReal (2*t) ∂P :=
        lintegral_mono_ae (hPath.mono fun _ hw => hw.2)
      _ = _ := by simp
  rw [hInt] at hLower hUpper
  exact ⟨hLower,hUpper⟩
