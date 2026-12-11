-- Prove2me | solution 1 for YM189.su3_sym_square_field_and_2block_constants
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:08:12.388175+00:00
-- url     : https://prove2.me/submissions/d791b5ea-bd56-4b20-90fb-904315edae5a

theorem solution :
    -- Cleared by 18: H_1_max = 17, -H_1_min = 10, osc = 27
    (12 * 8 * 3 + 6 * 3 = 17 * 18) ∧
    (12 * 8 * 3 / 2 + 6 * 6 = 10 * 18) ∧
    (17 + 10 = 27) ∧
    -- Exact skew-Hermitian cancellation (cleared by 72 and 24):
    (9 + 1 = 10) ∧
    (1 + 1 = 2) ∧
    -- Exact Hermitian bound (cleared by 36): 9 + 8 = 17 (< 18 = 3/2 * 12 < 19), 9 + 16 = 25 (< 27 = 9/4 * 12)
    (9 + 8 = 17) ∧
    (9 + 16 = 25) ∧
    (17 < 18) ∧
    (25 < 27) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩
