-- Prove2me | solution 2 for YM183.haar_w1_strictly_sharper_than_poincare
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:43:41.691122+00:00
-- url     : https://prove2.me/submissions/5cfb0994-0927-4e6c-96c8-23675554f8a4

theorem solution :
    12 * 8 * 8 * (10000 * 10000) < 81 * (31415 * 31415) ∧
    16 * 8 = 128 ∧
    (9 * 31415) * 1000 > 128 * 220886 := by
  refine ⟨by decide, by decide, by decide⟩
