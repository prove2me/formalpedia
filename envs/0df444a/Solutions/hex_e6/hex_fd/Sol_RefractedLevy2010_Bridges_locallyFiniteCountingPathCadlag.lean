-- Prove2me | solution 1 for RefractedLevy2010.Bridges.locallyFiniteCountingPathCadlag
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:59:41.358722+00:00
-- url     : https://prove2.me/submissions/ce988513-4316-43ca-a216-de7943bfe0ff

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths

open MeasureTheory Set Filter BellWilliams2001.ThresholdPolicy
open scoped Topology ENNReal
noncomputable section

theorem solution (μ : Measure ℝ) (hfin : ∀ t : ℝ, μ (Ioc 0 t) < ⊤) :
    IsCadlag (fun t => (μ (Ioc 0 t)).toReal) := by
  let F (t : ℝ) := (μ (Ioc (0:ℝ) t)).toReal
  have hM : Monotone F := fun s t hst =>
    ENNReal.toReal_mono (hfin t).ne (measure_mono (Ioc_subset_Ioc_right hst))
  refine ⟨fun t ht => ?_,fun t ht => ⟨_,hM.tendsto_leftLim t⟩⟩
  obtain ⟨v,hV,hvt,hLt⟩ :=
    exists_seq_strictAnti_tendsto' (show t < t+1 by linarith)
  have hV' (n : ℕ) : t<v n := (hvt n).1
  have hEq : (⋂ n,Ioc (0:ℝ) (v n)) = Ioc 0 t := by
    ext s
    simp only [mem_iInter,mem_Ioc]
    constructor
    · intro hs
      exact ⟨(hs 0).1,ge_of_tendsto' hLt (fun n => (hs n).2)⟩
    · intro hs n
      exact ⟨hs.1,hs.2.trans (hV' n).le⟩
  have hF : Tendsto (fun n => F (v n)) atTop (𝓝 (F t)) := by
    apply (ENNReal.tendsto_toReal (hfin t).ne).comp
    rw [← hEq]
    exact tendsto_measure_iInter_atTop (fun _ => nullMeasurableSet_Ioc)
      (fun n m h => Ioc_subset_Ioc_right (hV.antitone h)) ⟨0,(hfin _).ne⟩
  rw [ContinuousWithinAt,tendsto_order]
  constructor
  · intro a ha
    exact (eventually_mem_nhdsWithin (a := t) (s := Ici t)).mono
      (fun s hs => ha.trans_le (hM hs))
  · intro a ha
    obtain ⟨n,hn⟩ := ((tendsto_order.mp hF).2 a ha).exists
    have h : ∀ᶠ s in 𝓝[≥] t, s < v n :=
      (show ∀ᶠ s in 𝓝 t, s < v n from Iio_mem_nhds (hV' n)).filter_mono nhdsWithin_le_nhds
    exact h.mono (fun s hs => (hM (le_of_lt hs)).trans_lt hn)
