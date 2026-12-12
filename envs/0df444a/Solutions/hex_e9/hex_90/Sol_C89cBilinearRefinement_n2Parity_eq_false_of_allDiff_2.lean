-- Prove2me | solution 2 for C89cBilinearRefinement.n2Parity_eq_false_of_allDiff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:26:59.823997+00:00
-- url     : https://prove2.me/submissions/f50f9716-e8e1-4ebc-900d-23b97d87ccd3

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem solution :
    ∀ ps : List (Bool × Bool), allDiff ps = true → n2Parity ps = false
  | [], _ => rfl
  | (a, b) :: rest, h => by
    simp only [allDiff, Bool.and_eq_true, bne_iff_ne] at h
    rcases h with ⟨hneq, hrest⟩
    have hand : (a && b) = false := by cases a <;> cases b <;> simp_all
    simp only [n2Parity, hand, Bool.false_xor]
    exact solution rest hrest
