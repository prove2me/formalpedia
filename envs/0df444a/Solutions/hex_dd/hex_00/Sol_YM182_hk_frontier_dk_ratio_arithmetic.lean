-- Prove2me | solution 1 for YM182.hk_frontier_dk_ratio_arithmetic
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:30:52.594101+00:00
-- url     : https://prove2.me/submissions/c84546b8-7033-4e1c-8fa7-b700c551a216

theorem solution :
    (1361 * 101322 < 1380 * 100000) ∧
    (12569 * 109 < 1380 * 1000) ∧
    (14380 * 959 < 1380 * 10000) := by
  refine ⟨by decide, by decide, by decide⟩
