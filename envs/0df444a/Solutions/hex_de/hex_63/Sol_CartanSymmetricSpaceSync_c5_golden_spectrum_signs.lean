-- Prove2me | solution 1 for CartanSymmetricSpaceSync.c5_golden_spectrum_signs
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:40:41.899982+00:00
-- url     : https://prove2.me/submissions/a8fe8d1b-5544-4b5f-8a46-7f41c6622142

theorem solution (s : Int) (hs : 2 ≤ s) :
    (1 : Int) * 1 < 5 ∧ 0 < s - 1 ∧ 0 < s ∧ 0 < 5 + s := by
  exact ⟨by decide, by omega, by omega, by omega⟩
