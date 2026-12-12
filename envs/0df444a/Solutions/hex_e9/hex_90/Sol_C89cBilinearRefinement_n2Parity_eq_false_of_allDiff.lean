-- Prove2me | solution 1 for C89cBilinearRefinement.n2Parity_eq_false_of_allDiff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:23:08.233259+00:00
-- url     : https://prove2.me/submissions/ab2ccb19-b80d-4d51-b2e0-d0767d1f6f54

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem solution :
    ∀ ps : List (Bool × Bool), allDiff ps = true → n2Parity ps = false := by
  intro ps
  induction ps with
  | nil => intro _; rfl
  | cons p r ih =>
    obtain ⟨a, b⟩ := p
    intro h
    simp only [allDiff, Bool.and_eq_true] at h
    simp only [n2Parity, ih h.2]
    cases a <;> cases b <;> simp_all
