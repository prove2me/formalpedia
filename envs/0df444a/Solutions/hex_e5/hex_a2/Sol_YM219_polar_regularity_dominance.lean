-- Prove2me | solution 1 for YM219.polar_regularity_dominance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:48:29.873824+00:00
-- url     : https://prove2.me/submissions/135d74e1-5eb7-4532-85b4-5d61d1cf932f

theorem solution :
    3 * 264 = 792 ∧ 8 * 49 = 392 ∧
    792 * 1000000 > 392 * 1421 * 1421 ∧
    264 * 1000000 > 3 * 49 * 1340 * 1340 := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · decide
  · decide
