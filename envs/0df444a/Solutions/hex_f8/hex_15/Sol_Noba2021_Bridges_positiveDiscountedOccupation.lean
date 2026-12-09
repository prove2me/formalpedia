-- Prove2me | solution 1 for Noba2021.Bridges.positiveDiscountedOccupation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:32:56.332807+00:00
-- url     : https://prove2.me/submissions/b5e9fb0a-9229-4cf2-abaf-326663af3a4d

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : ℝ → Ω → ℝ)
    (a b q : ℝ) (hab : a < b)
    (hm : Measurable (fun z : Ω × ℝ => Y z.2 z.1))
    (hY : ∀ᵐ ω ∂P, Y 0 ω = b ∧
      ContinuousWithinAt (fun t => Y t ω) (Ici (0:ℝ)) 0) :
    0 < ∫⁻ ω, ∫⁻ t in Ici (0:ℝ),
      (Ici a).indicator (fun _ => ENNReal.ofReal (Real.exp (-q*t))) (Y t ω) ∂volume ∂P := by
  let f (z : Ω × ℝ) := if a ≤ Y z.2 z.1 then ENNReal.ofReal (Real.exp (-q*z.2)) else 0
  have hw : Measurable (fun z : Ω × ℝ => ENNReal.ofReal (Real.exp (-q*z.2))) := by fun_prop
  have hf : Measurable f := Measurable.ite (measurableSet_le measurable_const hm) hw measurable_const
  have hform (ω : Ω) (t : ℝ) :
      f (ω,t) = (Ici a).indicator (fun _ => ENNReal.ofReal (Real.exp (-q*t))) (Y t ω) := by
    classical
    by_cases h : a ≤ Y t ω <;> simp [f,h,indicator_of_mem,indicator_of_notMem]
  simp_rw [← hform]
  let I (ω : Ω) := ∫⁻ t in Ici (0:ℝ), f (ω,t) ∂volume
  have hmI : Measurable I := hf.lintegral_prod_right'
  have hI : ∀ᵐ ω ∂P, 0 < I ω := by
    filter_upwards [hY] with ω ho
    have H := (ho.2.tendsto.eventually (lt_mem_nhds (show a < Y 0 ω by rwa [ho.1])))
    rcases (Metric.mem_nhdsWithin_iff.mp H) with ⟨δ,hδ,hr⟩
    have hpos (t : ℝ) (ht : t ∈ Ioo (0:ℝ) δ) : 0 < f (ω,t) := by
      have hh : t ∈ Metric.ball 0 δ ∩ Ici (0:ℝ) := by
        refine ⟨?_,ht.1.le⟩
        rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht.1]
        exact ht.2
      have ht' : a < Y t ω := hr hh
      unfold f
      rw [if_pos ht'.le]
      exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    have hm' : Measurable (fun t : ℝ => f (ω,t)) := hf.comp (measurable_const.prodMk measurable_id)
    apply lt_of_le_of_ne zero_le
    intro hz
    have hz' : (fun t : ℝ => f (ω,t)) =ᵐ[volume.restrict (Ici (0:ℝ))] 0 :=
      (lintegral_eq_zero_iff hm').mp hz.symm
    have ho' : ∀ᵐ t : ℝ ∂volume.restrict (Ioo (0:ℝ) δ), f (ω,t) = 0 :=
      ae_mono (Measure.restrict_mono ((fun _ ht => ht.1.le)) le_rfl) hz'
    have hno : ∀ᵐ t : ℝ ∂volume.restrict (Ioo (0:ℝ) δ), False := by
      filter_upwards [ho',ae_restrict_mem measurableSet_Ioo] with t hz ht
      exact (hpos t ht).ne' hz
    have hh := ae_iff.mp hno
    simp [Measure.restrict_apply,Real.volume_Ioo] at hh
    exact hδ.not_ge hh
  change 0 < ∫⁻ ω, I ω ∂P
  apply lt_of_le_of_ne zero_le
  intro hz
  have hh : ∀ᵐ ω ∂P, False := by
    filter_upwards [hI,(lintegral_eq_zero_iff hmI).mp hz.symm] with ω hp he
    exact hp.ne' he
  simpa using ae_iff.mp hh
