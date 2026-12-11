-- Prove2me | solution 1 for YM190.wv31_equitable_quotient_and_defect
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:55:36.290927+00:00
-- url     : https://prove2.me/submissions/61591cba-a723-4b67-9c9f-6167ab79c20e

theorem solution :
    (1 + 8 + 12 + 8 + 2 = 31) ∧
    (8 * 7 + 24 * 14 + 24 * 14 + 8 * 14 = 840) ∧
    (8 = 2 * 4) ∧ (56 = 2 * 28) ∧
    (0 + 8 + 0 + 0 + 0 = 8) ∧ (0 + 24 + 24 + 8 + 0 = 56) ∧
    (1 + 0 + 3 + 0 + 0 = 4) ∧ (3 + 12 + 15 + 7 + 1 = 38) ∧
    (0 + 2 + 0 + 2 + 0 = 4) ∧ (2 + 10 + 8 + 8 + 2 = 30) ∧
    (0 + 0 + 3 + 0 + 1 = 4) ∧ (1 + 7 + 12 + 6 + 3 = 29) ∧
    (0 + 0 + 0 + 4 + 0 = 4) ∧ (0 + 4 + 12 + 12 + 0 = 28) ∧
    (28 * 31 - 840 = 28) ∧
    (840 < 28 * 31) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩
