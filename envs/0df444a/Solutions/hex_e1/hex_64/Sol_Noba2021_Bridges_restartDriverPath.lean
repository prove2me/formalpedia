-- Prove2me | solution 1 for Noba2021.Bridges.restartDriverPath
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:16:58.207427+00:00
-- url     : https://prove2.me/submissions/d06e0b13-682f-4b7f-9100-4d66d67d2730

import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open MeasureTheory Set Filter
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped Topology
set_option autoImplicit false

theorem solution (Y : ℝ → ℝ) (s c b : ℝ) (hs : 0 ≤ s) (hb : 0 < b)
    (hB : Y s+c ∈ Icc 0 b)
    (hY : ∀ t, ContinuousWithinAt Y (Ici t) t)
    (hYl : ∀ t, ∃ l, Tendsto Y (𝓝[<] t) (𝓝 l)) :
    PathHyp (fun t => Y (max s t)+c) b := by
  refine ⟨hb,?_,?_,?_⟩
  · intro t
    have hm : ContinuousWithinAt (fun z : ℝ => max s z) (Ici t) t :=
      (continuous_const.max continuous_id).continuousWithinAt
    exact ((hY (max s t)).comp hm (fun (z : ℝ) (hz : z ∈ Ici t) => show max s t ≤ max s z from max_le_max_left s hz)).add
      continuousWithinAt_const
  · intro t
    by_cases h : t ≤ s
    · refine ⟨Y s+c,tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz' : z < t := hz
      rw [max_eq_left (hz'.le.trans h)]
    · obtain ⟨l,hl⟩ := hYl t
      refine ⟨l+c,(hl.add tendsto_const_nhds).congr' ?_⟩
      have he : ∀ᶠ z in 𝓝[<] t, s < z := by
        exact mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (lt_of_not_ge h))
      exact he.mono (fun z hz => by change Y z+c = Y (max s z)+c; rw [max_eq_right hz.le])
  · intro t ht
    change Y (max s t)+c ∈ Icc 0 b
    rw [max_eq_left (ht.le.trans hs)]
    exact hB
