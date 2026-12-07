-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.zero_cumulant_derivative_from_integral_equation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:51:58.377109+00:00
-- url     : https://prove2.me/submissions/5c5389e6-7d6b-4601-9a0c-7324f7561f96

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (U : ℝ → Time → ℝ) (ψ : ℝ → ℝ) (hψ : Continuous ψ)
    (hU : ∀ t : ℝ, Monotone (U t) ∧ ∀ q, 0 ≤ U t q)
    (hm : Measurable (fun t => U t 0))
    (hC : ContinuousOn (fun t => U t 1) (Ici 0))
    (hInt : ∀ t ≥ 0, U t 0 = ∫ s in 0..t, -(ψ (U s 0))) :
    U 0 0 = 0 ∧ ∀ t ≥ 0,
      HasDerivWithinAt (fun s => U s 0) (-(ψ (U t 0))) (Ici 0) t := by
  refine ⟨by simpa using hInt 0 le_rfl,?_⟩
  intro t ht
  let G (s : ℝ) := -(ψ (U s 0))
  let T := t+1
  have htT : t < T := lt_add_one t
  have hT : 0 ≤ T := ht.trans htT.le
  have hC1 : ContinuousOn (fun t => U t 1) (Icc 0 T) := hC.mono Icc_subset_Ici_self
  obtain ⟨s,hs,hS⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) T).Nonempty from ⟨0,le_rfl,hT⟩) hC1
  let R := U s 1
  have hR : 0 ≤ R := (hU s).2 1
  obtain ⟨z,hz,hZ⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) R).Nonempty from ⟨0,le_rfl,hR⟩) hψ.norm.continuousOn
  have hMeas : Measurable G := (hψ.measurable.comp hm).neg
  have hBound (r : ℝ) (hr : r ∈ Icc (0:ℝ) T) : ‖G r‖ ≤ ‖ψ z‖ := by
    have H : U r 0 ∈ Icc (0:ℝ) R :=
      ⟨(hU r).2 0,((hU r).1 zero_le_one).trans (hS hr)⟩
    change ‖-(ψ (U r 0))‖ ≤ ‖ψ z‖
    rw [norm_neg]
    exact hZ H
  have hi : IntegrableOn G (Icc 0 T) := by
    letI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc 0 T)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
    exact Integrable.of_bound hMeas.aestronglyMeasurable ‖ψ z‖
      ((ae_restrict_mem measurableSet_Icc).mono hBound)
  have hc : ContinuousOn (fun r => U r 0) (Icc 0 T) := by
    apply (intervalIntegral.continuousOn_primitive hi).congr
    intro r hr
    have H := hInt r hr.1
    rwa [intervalIntegral.integral_of_le hr.1] at H
  have hCG : ContinuousOn G (Icc 0 T) := (hψ.comp_continuousOn hc).neg
  have hIt : IntervalIntegrable G volume 0 t := by
    apply IntegrableOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact
    (hi.mono_set (Icc_subset_Icc_right htT.le))
  have hTc : Icc (0 : ℝ) T ∈ 𝓝[Ici (0 : ℝ)] t := by
    have hA : Iio T ∈ 𝓝[Ici (0 : ℝ)] t := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htT)
    have hB : Ici (0 : ℝ) ∈ 𝓝[Ici (0 : ℝ)] t := self_mem_nhdsWithin
    exact mem_of_superset (inter_mem hB hA) (fun s hs => ⟨hs.1,hs.2.le⟩)
  have hDer : HasDerivWithinAt (fun b => ∫ s in 0..b, G s) (G t) (Ici 0) t := by
    by_cases h : t = 0
    · subst t
      have hA : Icc (0 : ℝ) T ∈ 𝓝[Ioi (0 : ℝ)] 0 :=
        nhdsWithin_mono _ Ioi_subset_Ici_self hTc
      exact intervalIntegral.integral_hasDerivWithinAt_right (s := Ici 0) (t := Ioi 0)
        hIt hMeas.stronglyMeasurable.stronglyMeasurableAtFilter
        ((hCG 0 ⟨le_rfl,hT⟩).mono_of_mem_nhdsWithin hA)
    · have hpos : 0 < t := lt_of_le_of_ne ht (Ne.symm h)
      have H := (hCG t ⟨ht,htT.le⟩).continuousAt (Icc_mem_nhds hpos htT)
      exact (intervalIntegral.integral_hasDerivAt_right hIt
        hMeas.stronglyMeasurable.stronglyMeasurableAtFilter H).hasDerivWithinAt
  exact hDer.congr (fun r hr => hInt r hr) (hInt t ht)
