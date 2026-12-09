-- Prove2me | solution 1 for FrontierF134.johnson_even_tail_div
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:23:28.234532+00:00
-- url     : https://prove2.me/submissions/f904ced4-0e50-4abd-8789-e3d0dd443b0b

theorem solution (k : Nat) (hk : 2 ≤ k) :
    2 ∣ (2 * k - 2) := by
  refine ⟨k - 1, by omega⟩
