-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.AppB.heavy_path_cut_network
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:19:48.562986+00:00
-- url     : https://prove2.me/submissions/68fcd3c1-8d1d-4b07-b921-7315151caa5d

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (G : Network) (hV : G.Valid) (r : ℕ) (H : ℝ) (X : Finset ℕ) (hr : r ∉ X)
    (v : ℕ) (hv : v ∈ X)
    -- v is reached from r along arcs of capacity at least H
    (hpath : Relation.ReflTransGen
      (fun x y => ∃ e ∈ G.arcs, e.tail = x ∧ e.head = y ∧ H ≤ e.capacity) r v) :
    -- then the sink side X pays at least H
    H ≤ cut G X := by
  induction hpath with
  | refl => exact absurd hv hr
  | tail _ hst ih =>
    rename_i u w _
    by_cases hu : u ∈ X
    · exact ih hu
    obtain ⟨e, he, htl, hhd, hH⟩ := hst
    have hle : e.capacity ≤ cut G X := by
      unfold cut weight
      apply List.single_le_sum
      · intro x hx
        rw [List.mem_map] at hx
        obtain ⟨e', he', rfl⟩ := hx
        split_ifs
        · exact (hV e' he').2.2
        · exact le_refl 0
      · rw [List.mem_map]
        refine ⟨e, he, ?_⟩
        rw [if_pos ⟨mem_sdiff.mpr ⟨(hV e he).1, htl ▸ hu⟩, hhd ▸ hv⟩]
    linarith
