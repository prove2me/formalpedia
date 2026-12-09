-- Prove2me | solution 1 for Noba2021.Bridges.quadraticEnergyAtZeroCutoff
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:17:15.865015+00:00
-- url     : https://prove2.me/submissions/af11e553-4134-47e7-9557-48be1d8f4d68

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (ν : Measure ℝ)
    (hν : IntegrableOn (fun z : ℝ => z^2) {z : ℝ | |z|<1} ν) :
    Tendsto (fun η : ℝ => ∫ z in {z : ℝ | |z|<η}, z^2 ∂ν)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let V := {z : ℝ | |z|<1}
  let A (η : ℝ) := {z : ℝ | |z|<η}
  let G (η : ℝ) (z : ℝ) := (A η).indicator (fun z => z^2) z
  let B (z : ℝ) := V.indicator (fun z => z^2) z
  have hv : MeasurableSet V := measurableSet_lt measurable_abs measurable_const
  have ha (η : ℝ) : MeasurableSet (A η) := measurableSet_lt measurable_abs measurable_const
  have hB : Integrable B ν := hν.integrable_indicator hv
  have hm (η : ℝ) : AEStronglyMeasurable (G η) ν :=
    ((measurable_id.pow_const 2).indicator (ha η)).aestronglyMeasurable
  have hη : ∀ᶠ η : ℝ in 𝓝[>] (0:ℝ), η≤1 := by
    have H : ∀ᶠ η : ℝ in 𝓝[>] (0:ℝ), η<1 :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ)<1 by norm_num))
    exact H.mono (fun _ h => h.le)
  have hD : ∀ᶠ η : ℝ in 𝓝[>] (0:ℝ), ∀ᵐ z ∂ν, ‖G η z‖≤B z := by
    filter_upwards [hη] with η hη
    refine Eventually.of_forall (fun z => ?_)
    by_cases hz : z∈A η
    · have hV : z∈V := (show |z|<η from hz).trans_le hη
      change ‖(A η).indicator (fun z : ℝ => z^2) z‖ ≤ V.indicator (fun z : ℝ => z^2) z
      rw [indicator_of_mem hz,indicator_of_mem hV,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg z)]
    · change ‖(A η).indicator (fun z : ℝ => z^2) z‖ ≤ V.indicator (fun z : ℝ => z^2) z
      rw [indicator_of_notMem hz,norm_zero]
      exact indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hP (z : ℝ) : Tendsto (fun η => G η z) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := by
    by_cases h : z=0
    · subst z
      have H : (fun η : ℝ => G η 0)=(fun _ : ℝ => (0:ℝ)) := by
        funext η; simp [G]
      rw [H]
      exact tendsto_const_nhds
    · have hz : 0 < |z| := abs_pos.mpr h
      have H : ∀ᶠ η : ℝ in 𝓝[>] (0:ℝ), η < |z| :=
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hz)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [H] with η hη
      have hb : z∉A η := fun hA => (show |z|<η from hA).not_ge hη.le
      exact (indicator_of_notMem hb _).symm
  have H := tendsto_integral_filter_of_dominated_convergence (μ:=ν) (F:=G)
    (f:=fun _ : ℝ => (0:ℝ)) B (Eventually.of_forall hm) hD hB (Eventually.of_forall hP)
  simp_rw [G,integral_indicator (ha _),integral_zero] at H
  exact H
