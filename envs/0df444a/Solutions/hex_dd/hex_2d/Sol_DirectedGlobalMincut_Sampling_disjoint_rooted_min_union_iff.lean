-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.disjoint_rooted_min_union_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:29:52.217278+00:00
-- url     : https://prove2.me/submissions/eb7be738-8d7f-4eee-acc9-cd7cac4eb9e2

import Mathlib
import Theorems.hex_2e.hex_fd.Thm_DirectedGlobalMincut_Sampling_in_cut_disjoint_union

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (A B : Finset (Fin n)) (hA : IsRootedMinimum G w r A) (hB : IsRootedMinimum G w r B)
    (hAB : Disjoint A B) :
    IsRootedMinimum G w r (A ∪ B) ↔
      cutWeight G w A ≤ ∑ e ∈ G.arcs.filter (fun e => (G.tail e ∈ A ∧ G.head e ∈ B) ∨
        (G.tail e ∈ B ∧ G.head e ∈ A)), w e := by
  have h := in_cut_disjoint_union G w A B hAB
  have hAB' : cutWeight G w A = cutWeight G w B := le_antisymm (hA.2 B hB.1) (hB.2 A hA.1)
  have hcut : IsRootedCut r (A ∪ B) := ⟨hA.1.1.mono Finset.subset_union_left, by
    simp only [Finset.mem_union, not_or]; exact ⟨hA.1.2, hB.1.2⟩⟩
  constructor
  · intro hU
    have := hU.2 A hA.1
    linarith
  · intro hc
    exact ⟨hcut, fun U hU => by have := hB.2 U hU; linarith⟩
