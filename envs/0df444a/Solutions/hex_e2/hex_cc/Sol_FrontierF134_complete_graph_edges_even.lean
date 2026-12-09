-- Prove2me | solution 1 for FrontierF134.complete_graph_edges_even
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:25:26.301499+00:00
-- url     : https://prove2.me/submissions/6ebe29b8-9a9c-43fb-a66f-7c9fa3d86e75

theorem solution (n : Nat) :
    2 ∣ n * (n - 1) := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · refine ⟨(n / 2) * (n - 1), ?_⟩
    have hn : n = 2 * (n / 2) := by omega
    calc
      n * (n - 1) = (2 * (n / 2)) * (n - 1) := congrArg (· * (n - 1)) hn
      _ = 2 * ((n / 2) * (n - 1)) := Nat.mul_assoc 2 (n / 2) (n - 1)
  · refine ⟨n * ((n - 1) / 2), ?_⟩
    have hn : n - 1 = 2 * ((n - 1) / 2) := by omega
    calc
      n * (n - 1) = n * (2 * ((n - 1) / 2)) := congrArg (n * ·) hn
      _ = 2 * (n * ((n - 1) / 2)) := Nat.mul_left_comm n 2 ((n - 1) / 2)
