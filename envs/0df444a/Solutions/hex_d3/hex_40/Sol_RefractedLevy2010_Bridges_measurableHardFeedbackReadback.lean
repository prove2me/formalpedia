-- Prove2me | solution 1 for RefractedLevy2010.Bridges.measurableHardFeedbackReadback
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:10:00.144666+00:00
-- url     : https://prove2.me/submissions/380efa01-4ae1-4901-8f0f-ac38d0fa493a

import Mathlib
import Theorems.hex_ed.hex_9a.Thm_RefractedLevy2010_Bridges_jointlyMeasurablePicardIteration
import Theorems.hex_86.hex_e6.Thm_RefractedLevy2010_Bridges_boundedFeedbackPicardLimit
import Theorems.hex_b1.hex_c7.Thm_RefractedLevy2010_Bridges_orderedRamp
import Theorems.hex_54.hex_24.Thm_RefractedLevy2010_Bridges_feedbackLimitBounds
import Theorems.hex_94.hex_e0.Thm_RefractedLevy2010_Bridges_rampRecognizesHardSolution

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (F : ℝ → Ω → ℝ) (hF : Measurable (Function.uncurry F))
    (δ b : ℝ) (hδ : 0 ≤ δ) :
    ∃ L : ℝ → Ω → ℝ, Measurable (Function.uncurry L) ∧
      ∀ (ω : Ω) (U : ℝ → ℝ), Measurable U →
        (∀ t ≥ 0, U t = F t ω - δ * ∫ s in (0 : ℝ)..t, if b < U s then (1 : ℝ) else 0) →
        ∀ t ≥ 0, U t = L t ω := by
  classical
  obtain ⟨r,hr,hrX,hrN,hrBounds,hrLip,hrLim⟩ := RefractedLevy2010.Bridges.orderedRamp b
  have H (n : ℕ) := RefractedLevy2010.Bridges.jointlyMeasurablePicardIteration F hF (r n) (hr n).measurable δ
  choose C hCm hC0 hC using H
  have L (n : ℕ) (ω : Ω) :=
    RefractedLevy2010.Bridges.boundedFeedbackPicardLimit (fun s => F s ω)
      (hF.comp (measurable_id.prodMk measurable_const)) (r n) (hr n) δ ((n : ℝ)+1)
      hδ (by positivity) (fun z => by rw [abs_of_nonneg (hrBounds n z).1]; exact (hrBounds n z).2)
      (hrLip n) (fun k s => C n k s ω) (fun s => hC0 n s ω) (fun k s => hC n k s ω)
  choose c hcm hct hceq using L
  let C' (n : ℕ) (t : ℝ) (ω : Ω) : ℝ := if 0 ≤ t then c n ω t else 0
  have hC' (n : ℕ) : Measurable (Function.uncurry (C' n)) := by
    let A (k : ℕ) (z : ℝ × Ω) := if 0 ≤ z.1 then C n k z.1 z.2 else 0
    refine measurable_of_tendsto_metrizable (f := A)
      (fun k => (hCm n k).ite (measurableSet_le measurable_const measurable_fst) measurable_const)
      (tendsto_pi_nhds.mpr fun z => ?_)
    by_cases hz : 0 ≤ z.1
    · simpa only [A, Function.uncurry, C', if_pos hz] using hct n z.2 z.1 hz
    · simpa [A,C',Function.uncurry,hz] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  let V (n : ℕ) (t : ℝ) (ω : Ω) := F t ω - C' n t ω
  have hVm (n : ℕ) : Measurable (Function.uncurry (V n)) := hF.sub (hC' n)
  have heq (ω : Ω) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
      V n t ω = F t ω - δ * ∫ s in (0 : ℝ)..t, r n (V n s ω) := by
    have he : (∫ s in (0 : ℝ)..t, r n (V n s ω)) =
        ∫ s in (0 : ℝ)..t, r n (F s ω-c n ω s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht] at hs
      simp [V,C',hs.1]
    rw [he]
    simp only [V,C',if_pos ht,hceq n ω t ht]
  have B (ω : Ω) := RefractedLevy2010.Bridges.feedbackLimitBounds (fun t => F t ω) (hF.comp (measurable_id.prodMk measurable_const)) δ b hδ
    (fun n t => V n t ω) r (fun n => (hVm n).comp (measurable_id.prodMk measurable_const))
    (fun n => (hr n).measurable) hrX hrN hrBounds hrLim (heq ω)
  choose u _hu hlim huB using B
  let L : ℝ → Ω → ℝ := fun t ω => if 0 ≤ t then u ω t else 0
  have hL : Measurable (Function.uncurry L) := by
    let A (n : ℕ) (z : ℝ × Ω) := if 0 ≤ z.1 then V n z.1 z.2 else 0
    apply measurable_of_tendsto_metrizable (f := A)
      (fun n => (hVm n).ite (measurableSet_le measurable_const measurable_fst) measurable_const)
    refine tendsto_pi_nhds.mpr fun z => ?_
    by_cases hz : 0 ≤ z.1
    · simpa only [A,L,Function.uncurry,if_pos hz] using hlim z.2 z.1 hz
    · simpa only [A,L,Function.uncurry,if_neg hz] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  refine ⟨L,hL,?_⟩
  intro ω U hU hEq t ht
  have hR := RefractedLevy2010.Bridges.rampRecognizesHardSolution (fun s => F s ω) U hU
    (fun n s => V n s ω) r
    (fun n => (hVm n).comp (measurable_id.prodMk measurable_const))
    (fun n => (hr n).measurable) hrX hrBounds b δ hδ hrLim hEq (heq ω) t ht
  have htend : Tendsto (fun n => V n t ω) atTop (𝓝 (U t)) :=
    hR.tendsto_at ⟨ht,le_rfl⟩
  have hL' : L t ω = u ω t := by simp only [L,if_pos ht]
  rw [hL']
  exact tendsto_nhds_unique htend (hlim ω t ht)
