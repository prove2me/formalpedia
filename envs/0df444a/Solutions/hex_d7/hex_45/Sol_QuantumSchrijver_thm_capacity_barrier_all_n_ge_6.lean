-- Prove2me | solution 1 for QuantumSchrijver.thm_capacity_barrier_all_n_ge_6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:47:18.091834+00:00
-- url     : https://prove2.me/submissions/9ea57835-6df2-43c7-8762-7f9340b891d3

import Mathlib
theorem solution : ∀ n : Nat, 6 ≤ n → (n + 2) * (n + 2) < 2 ^ (n + 1) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have : (k+1+2)*(k+1+2) < 2*((k+2)*(k+2)) := by nlinarith
    calc (k+1+2)*(k+1+2) < 2*((k+2)*(k+2)) := this
      _ < 2*2^(k+1) := by omega
      _ = 2^(k+1+1) := by ring
