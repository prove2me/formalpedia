-- Prove2me | solution 1 for sudoku16_xor_any_84_cells_miss_a_legal_change
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-12-01T19:52:58.075173+00:00
-- url     : https://prove2.me/submissions/d9691ac7-ae87-48f1-ab0e-57f63814c5d8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_94.hex_27.Thm_sudoku16_xor_84_clues_small_change_or_symmetry_of_one_of_twenty_masks
import Theorems.hex_05.hex_0b.Thm_sudoku16_xor_all_twenty_residual_84_clue_patterns_admit_a_second_completion
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
theorem solution :
    let xor4 : Fin 4 → Fin 4 → Fin 4 := fun x y =>
      ⟨(x.val ^^^ y.val) % 4, Nat.mod_lt _ (by decide)⟩
    let grid : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → Fin 4 × Fin 4 :=
      fun (a,b,c,d) => (xor4 a d, xor4 b c)
    let valid := fun (g : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → Fin 4 × Fin 4) =>
      (∀ a b c d c' d', g (a,b,c,d) = g (a,b,c',d') → c = c' ∧ d = d') ∧
      (∀ a b c d a' b', g (a,b,c,d) = g (a',b',c,d) → a = a' ∧ b = b') ∧
      (∀ a b c d b' d', g (a,b,c,d) = g (a,b',c,d') → b = b' ∧ d = d')
    ∀ s : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4), s.card = 84 →
      ∃ other, valid other ∧ other ≠ grid ∧ Disjoint s (Finset.univ.filter (fun p => other p ≠ grid p)) := by
  dsimp only
  intro s size
  rcases sudoku16_xor_84_clues_small_change_or_symmetry_of_one_of_twenty_masks s size with small | moved
  · obtain ⟨o,good,ne,_,avoid⟩ := small
    exact ⟨o,good,ne,avoid⟩
  · obtain ⟨m,hm,e,v,fixed,transport,covered⟩ := moved
    obtain ⟨o,good,ne,agree⟩ := sudoku16_xor_all_twenty_residual_84_clue_patterns_admit_a_second_completion m hm
    refine ⟨fun p => v (o (e p)),transport o good,?_,?_⟩
    · intro same
      apply ne
      funext p
      apply v.injective
      have h := (congrFun same (e.symm p)).trans (fixed (e.symm p)).symm
      simpa only [Equiv.apply_symm_apply] using h
    · apply Finset.disjoint_left.mpr
      intro p hp diff
      have wrong := (Finset.mem_filter.mp diff).2
      exact wrong ((congrArg v (agree (e p) (covered p hp))).trans (fixed p))
