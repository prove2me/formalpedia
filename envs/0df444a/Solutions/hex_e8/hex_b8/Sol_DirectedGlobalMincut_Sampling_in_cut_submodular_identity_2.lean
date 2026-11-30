-- Prove2me | solution 2 for DirectedGlobalMincut.Sampling.in_cut_submodular_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:00:13.53103+00:00
-- url     : https://prove2.me/submissions/8c64644f-bc8c-4368-9628-9032da45e1e8

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (w : Fin m → ℝ) (A B : Finset (Fin n)) :
    cutWeight G w A + cutWeight G w B =
      cutWeight G w (A ∩ B) + cutWeight G w (A ∪ B) +
        ∑ e ∈ G.arcs.filter (fun e => (G.tail e ∈ A \ B ∧ G.head e ∈ B \ A) ∨
          (G.tail e ∈ B \ A ∧ G.head e ∈ A \ B)), w e := by
  simp only [cutWeight, Digraph.enteringArcs, Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h1 : G.tail a ∈ A <;> by_cases h2 : G.tail a ∈ B <;>
    by_cases h3 : G.head a ∈ A <;> by_cases h4 : G.head a ∈ B <;>
    simp [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, h1, h2, h3, h4] <;> ring
