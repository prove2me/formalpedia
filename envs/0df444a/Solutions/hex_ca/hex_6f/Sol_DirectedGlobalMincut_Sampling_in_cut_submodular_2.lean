-- Prove2me | solution 2 for DirectedGlobalMincut.Sampling.in_cut_submodular
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:01:19.459427+00:00
-- url     : https://prove2.me/submissions/b97b0240-748e-47bf-807b-fcce068ce56c

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (A B : Finset (Fin n)) :
    cutWeight G w (A ∩ B) + cutWeight G w (A ∪ B) ≤ cutWeight G w A + cutWeight G w B := by
  simp only [cutWeight, Digraph.enteringArcs, Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  have := hw a
  by_cases h1 : G.tail a ∈ A <;> by_cases h2 : G.tail a ∈ B <;>
    by_cases h3 : G.head a ∈ A <;> by_cases h4 : G.head a ∈ B <;>
    simp [Finset.mem_inter, Finset.mem_union, h1, h2, h3, h4] <;> linarith
