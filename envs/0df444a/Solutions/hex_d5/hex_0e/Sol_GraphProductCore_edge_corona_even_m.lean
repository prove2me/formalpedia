-- Prove2me | solution 1 for GraphProductCore.edge_corona_even_m
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T12:19:11.326919+00:00
-- url     : https://prove2.me/submissions/1b11fbaf-6cd3-4e26-b970-221b8c783d6c

theorem solution (k : Nat) :
    2 ∣ (2 * k + 2) := by
  refine ⟨k + 1, ?_⟩
  omega
