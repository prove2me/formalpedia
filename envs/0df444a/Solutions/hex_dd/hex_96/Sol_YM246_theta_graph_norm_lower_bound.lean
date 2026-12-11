-- Prove2me | solution 1 for YM246.theta_graph_norm_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:42:54.745624+00:00
-- url     : https://prove2.me/submissions/4217473f-26eb-4ab1-b93f-e92e430596b6

import Definitions.hex_e6.hex_6a.Def_Core_9DATBP

open YM246

theorem solution (N : Nat) (hN : N ≥ 2) :
    N * N ≥ 4 ∧ 4 * (N * N) = 4 * (N * N - 1) + 4 := by
  match N, hN with
  | k + 2, _ =>
    have hexp : (k + 2) * (k + 2) = k * k + 4 * k + 4 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    constructor
    · rw [hexp]; omega
    · rw [hexp]; omega
