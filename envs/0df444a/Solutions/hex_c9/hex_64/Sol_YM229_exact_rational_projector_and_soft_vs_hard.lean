-- Prove2me | solution 1 for YM229.exact_rational_projector_and_soft_vs_hard
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:17:21.482919+00:00
-- url     : https://prove2.me/submissions/82a2c5f8-a160-4a54-9c24-94c0ee569c3c

theorem solution :
    (1 * 4 + 8 * 1 = 12) ∧
    (12 * 1 = 3 * 4) ∧
    (2 * 32 = 64) ∧
    (64 < 85) ∧
    (97 * 1 = 97) := by
  decide
