-- Prove2me | solution 1 for Noba2021.Bridges.cadlagPathClampAtZero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:08:48.067866+00:00
-- url     : https://prove2.me/submissions/c11dd29d-0110-45e5-913d-cad1d3d9cd30

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Topology
set_option autoImplicit false

theorem solution (Y : ℝ → ℝ)
    (hR : ∀ t, ContinuousWithinAt Y (Ici t) t)
    (hL : ∀ t, ∃ l : ℝ,Tendsto Y (𝓝[<] t) (𝓝 l)) :
    let V (t : ℝ) := Y (max t 0)
    (∀ t, ContinuousWithinAt V (Ici t) t) ∧ (∀ t,∃ l : ℝ,Tendsto V (𝓝[<] t) (𝓝 l)) := by
  let V (t : ℝ) := Y (max t 0)
  have hc : Continuous (fun t : ℝ => max t 0) := continuous_id.max continuous_const
  constructor
  · intro t
    exact (hR (max t 0)).comp (f := fun t : ℝ => max t 0) hc.continuousWithinAt
      (fun s hs => show max t 0 ≤ max s 0 from max_le_max_right _ hs)
  · intro t
    by_cases h : t≤0
    · refine ⟨Y 0,tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (congrArg Y (max_eq_right ((show s<t from hs).le.trans h))).symm
    · have hpos : 0<t := lt_of_not_ge h
      obtain ⟨l,hl⟩ := hL t
      refine ⟨l,hl.congr' ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hpos)] with s hs
      exact (congrArg Y (max_eq_left (show 0<s from hs).le)).symm
