-- Prove2me | solution 1 for addCircle_frontier_arc_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:42:33.494432+00:00
-- url     : https://prove2.me/submissions/63e7556c-8788-4d88-903c-4696510d4a0f

import Mathlib
import Definitions.hex_49.hex_3b.Def_OneMfld_CircleBlocks
import Theorems.hex_bc.hex_52.Thm_addCircle_arc_isClosed
import Theorems.hex_59.hex_d1.Thm_addCircle_arc_isOpen

set_option autoImplicit true
open Set
noncomputable section
theorem _root_.solution {c d : ℝ} (hcd : c ≤ d) :
    frontier (((↑) : ℝ → AddCircle (1:ℝ)) '' Icc c d) ⊆
      {((c : ℝ) : AddCircle (1:ℝ)), ((d : ℝ) : AddCircle (1:ℝ))} := by
  have hclosed := addCircle_arc_isClosed c d
  have hopen := addCircle_arc_isOpen c d
  have hint : ((↑) : ℝ → AddCircle (1:ℝ)) '' Ioo c d ⊆
      interior (((↑) : ℝ → AddCircle (1:ℝ)) '' Icc c d) :=
    interior_maximal (image_mono Ioo_subset_Icc_self) hopen
  intro z hz
  rw [hclosed.frontier_eq] at hz
  obtain ⟨⟨y, hy, rfl⟩, hz2⟩ := hz
  have hnot : y ∉ Ioo c d := fun hy' => hz2 (hint ⟨y, hy', rfl⟩)
  have hy' : y = c ∨ y = d := by
    rcases lt_or_eq_of_le hy.1 with h1 | h1
    · rcases lt_or_eq_of_le hy.2 with h2 | h2
      · exact absurd ⟨h1, h2⟩ hnot
      · exact Or.inr h2
    · exact Or.inl h1.symm
  rcases hy' with rfl | rfl
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ (mem_singleton _)
