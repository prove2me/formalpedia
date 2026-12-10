-- Prove2me | solution 2 for SinkhornTropicalCore.bipartite_dirichlet_nonneg_and_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:09:53.001686+00:00
-- url     : https://prove2.me/submissions/3faffd70-8cd1-4ade-8acf-82cb426ec708

import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z
import Theorems.hex_fc.hex_a5.Thm_SinkhornTropicalCore_bipartite_column_dirichlet_identity
import Theorems.hex_1e.hex_04.Thm_SinkhornTropicalCore_sq_nonneg

open SinkhornTropicalCore

theorem solution (p1 p2 x1 x2 : Int)
    (hp1 : 0 < p1) (hp2 : 0 < p2) :
    0 ≤ (p1 + p2) * (p1 * (x1 * x1) + p2 * (x2 * x2)) - (p1 * x1 + p2 * x2) * (p1 * x1 + p2 * x2) ∧
    ((p1 + p2) * (p1 * (x1 * x1) + p2 * (x2 * x2)) - (p1 * x1 + p2 * x2) * (p1 * x1 + p2 * x2) = 0 ↔
      x1 = x2) := by
  rw [bipartite_column_dirichlet_identity]
  have hp12 : 0 < p1 * p2 := Int.mul_pos hp1 hp2
  constructor
  · exact Int.mul_nonneg (Int.le_of_lt hp12) (sq_nonneg (x1 - x2))
  · constructor
    · intro hzero
      have hsq : (x1 - x2) * (x1 - x2) = 0 := by
        rcases Int.mul_eq_zero.mp hzero with h | h
        · omega
        · exact h
      have hdiff : x1 - x2 = 0 := by
        rcases Int.mul_eq_zero.mp hsq with h | h <;> exact h
      omega
    · intro heq
      rw [heq]
      simp
