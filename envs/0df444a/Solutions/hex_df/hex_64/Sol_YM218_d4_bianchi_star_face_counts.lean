-- Prove2me | solution 1 for YM218.d4_bianchi_star_face_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:50:10.389715+00:00
-- url     : https://prove2.me/submissions/e8e04447-287b-41ed-ae20-e7d68ec71760

theorem solution :
    1 + 3 * 3 = 10 ∧
    1 + 3 * 3 + 3 * 7 = 31 ∧
    1 + 4 * 5 = 21 ∧
    3 * 3 + 3 * 7 = 30 := by
  exact ⟨rfl, rfl, rfl, rfl⟩
