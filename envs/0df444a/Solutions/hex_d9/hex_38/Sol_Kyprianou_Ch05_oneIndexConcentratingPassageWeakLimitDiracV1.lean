-- Prove2me | solution 1 for Kyprianou.Ch05.oneIndexConcentratingPassageWeakLimitDiracV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:38:29.733401+00:00
-- url     : https://prove2.me/submissions/90616b83-e81a-4894-9065-3273405f77c4

import Theorems.hex_98.hex_97.Thm_Kyprianou_Ch05_boundedExpectationRareEventUpperV1
import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05
/-- Concentration of the two coordinates at one and zero forces a Dirac weak limit. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Real → Ω → Real × Real) (l : Filter Real) [NeBot l]
    (mu : Measure (Real × Real)) [IsProbabilityMeasure mu]
    (hM : ∀ᶠ x in l, AEMeasurable (Z x) P)
    (hNonneg : ∀ᶠ x in l, ∀ᵐ w ∂P, 0 ≤ (Z x w).2)
    (hW : ∀ f : Real × Real → Real, IsBoundedContinuousTest f →
      Tendsto (fun x => ∫ w, f (Z x w) ∂P) l (nhds (∫ z, f z ∂mu)))
    (hTail : ∀ e : Real, 0 < e →
      Tendsto (fun x => (P {w | |(Z x w).1-1| > e ∨ (Z x w).2 > e}).toReal)
        l (nhds 0)) : mu = Measure.dirac (1,0) := by
  let f : Real × Real → Real := fun z => min 1 (|(z.1)-1|+|z.2|)
  have hf : Continuous f := by unfold f; fun_prop
  have h01 (z : Real × Real) : 0 ≤ f z ∧ f z ≤ 1 :=
    ⟨le_min zero_le_one (add_nonneg (abs_nonneg _) (abs_nonneg _)),min_le_left _ _⟩
  have ht : IsBoundedContinuousTest f :=
    ⟨hf,⟨1,zero_le_one,fun z => by rw [abs_of_nonneg (h01 z).1]; exact (h01 z).2⟩⟩
  have hw := hW f ht
  have hle (e : Real) (he : 0 < e) : (∫ z, f z ∂mu) ≤ 2*e := by
    have hh := (hTail e he).add (tendsto_const_nhds (x := 2*e))
    rw [zero_add] at hh
    apply le_of_tendsto_of_tendsto hw hh
    filter_upwards [hM,hNonneg] with x hx hnn
    let B := {w : Ω | |(Z x w).1-1| > e ∨ (Z x w).2 > e}
    have hB : NullMeasurableSet B P := by
      apply NullMeasurableSet.union
      · exact ((hx.fst.sub_const 1).abs).nullMeasurable measurableSet_Ioi
      · exact hx.snd.nullMeasurable measurableSet_Ioi
    refine Kyprianou.Ch05.boundedExpectationRareEventUpperV1 P (fun w => f (Z x w))
      (hf.measurable.comp_aemeasurable hx) B hB (2*e) (by positivity)
      (Eventually.of_forall fun w => h01 (Z x w)) ?_
    filter_upwards [hnn] with w hn hnot
    have hh : |(Z x w).1-1| ≤ e ∧ (Z x w).2 ≤ e := by
      simpa [B,not_or,not_lt] using hnot
    apply (min_le_right _ _).trans
    rw [abs_of_nonneg hn]
    linarith [hh.1,hh.2]
  have hzero : (∫ z, f z ∂mu) = 0 := by
    have hn : 0 ≤ ∫ z, f z ∂mu := integral_nonneg (fun z => (h01 z).1)
    apply le_antisymm _ hn
    by_contra! hh
    have h := hle ((∫ z, f z ∂mu)/4) (by positivity)
    linarith
  have hi : Integrable f mu := Integrable.of_bound hf.measurable.aestronglyMeasurable 1
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (h01 z).1]
      exact (h01 z).2)
  have hz := (integral_eq_zero_iff_of_nonneg (fun z => (h01 z).1) hi).1 hzero
  have hAE : ∀ᵐ z ∂mu, z = (1,0) := by
    filter_upwards [hz] with z h
    change min 1 (|z.1-1|+|z.2|)=0 at h
    have h' : |z.1-1|+|z.2|=0 := by
      rcases le_total 1 (|z.1-1|+|z.2|) with hle | hle
      · rw [min_eq_left hle] at h
        norm_num at h
      · rwa [min_eq_right hle] at h
    have ha : |z.1-1|=0 := by linarith [abs_nonneg (z.1-1),abs_nonneg z.2]
    have hb : |z.2|=0 := by linarith [abs_nonneg (z.1-1),abs_nonneg z.2]
    exact Prod.ext (sub_eq_zero.mp (abs_eq_zero.mp ha)) (abs_eq_zero.mp hb)
  ext s hs
  by_cases hmem : ((1,0) : Real × Real) ∈ s
  · rw [Measure.dirac_apply' _ hs,indicator_of_mem hmem]
    have h : s =ᵐ[mu] univ := by
      filter_upwards [hAE] with z hz
      change (z ∈ s) = True
      rw [hz]
      exact eq_true hmem
    rw [measure_congr h,measure_univ]
    rfl
  · rw [Measure.dirac_apply' _ hs,indicator_of_notMem hmem]
    have h : s =ᵐ[mu] (∅ : Set (Real × Real)) := by
      filter_upwards [hAE] with z hz
      change (z ∈ s) = False
      rw [hz]
      exact eq_false hmem
    rw [measure_congr h,measure_empty]
