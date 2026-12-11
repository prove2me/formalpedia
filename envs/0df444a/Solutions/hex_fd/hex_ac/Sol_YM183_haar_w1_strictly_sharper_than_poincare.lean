-- Prove2me | solution 1 for YM183.haar_w1_strictly_sharper_than_poincare
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:43:19.198589+00:00
-- url     : https://prove2.me/submissions/2b1e9fd2-9add-4c5b-9ff8-94fcca061b8a

theorem solution :
    12 * 8 * 8 * (10000 * 10000) < 81 * (31415 * 31415) ∧
    16 * 8 = 128 ∧
    (9 * 31415) * 1000 > 128 * 220886 := by
  refine ⟨by decide, by decide, by decide⟩
