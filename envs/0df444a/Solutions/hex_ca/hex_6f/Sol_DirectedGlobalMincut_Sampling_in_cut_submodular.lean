-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.in_cut_submodular
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:56:40.29268+00:00
-- url     : https://prove2.me/submissions/779b9574-bf74-412e-8416-9a4750e526bd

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
