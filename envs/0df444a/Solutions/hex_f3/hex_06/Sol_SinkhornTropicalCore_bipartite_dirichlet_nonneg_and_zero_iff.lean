-- Prove2me | solution 1 for SinkhornTropicalCore.bipartite_dirichlet_nonneg_and_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:09:27.263986+00:00
-- url     : https://prove2.me/submissions/48c97773-24b5-4ed2-96f3-fc085707e170

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z

open SinkhornTropicalCore

theorem solution (p1 p2 x1 x2 : Int)
    (hp1 : 0 < p1) (hp2 : 0 < p2) :
    0 ≤ (p1 + p2) * (p1 * (x1 * x1) + p2 * (x2 * x2)) - (p1 * x1 + p2 * x2) * (p1 * x1 + p2 * x2) ∧
    ((p1 + p2) * (p1 * (x1 * x1) + p2 * (x2 * x2)) - (p1 * x1 + p2 * x2) * (p1 * x1 + p2 * x2) = 0 ↔
      x1 = x2) := by
  have key : (p1 + p2) * (p1 * (x1 * x1) + p2 * (x2 * x2)) - (p1 * x1 + p2 * x2) * (p1 * x1 + p2 * x2) = p1 * p2 * (x1 - x2) * (x1 - x2) := by ring
  rw [key]
  have hpp : 0 < p1 * p2 := mul_pos hp1 hp2
  refine ⟨?_, ?_⟩
  · have := mul_nonneg hpp.le (mul_self_nonneg (x1 - x2)); nlinarith
  · constructor
    · intro h
      have : p1 * p2 * ((x1 - x2) * (x1 - x2)) = 0 := by linarith [h, show p1*p2*(x1-x2)*(x1-x2) = p1*p2*((x1-x2)*(x1-x2)) by ring]
      rcases mul_eq_zero.1 this with h | h
      · omega
      · have := mul_self_eq_zero.1 h; omega
    · intro h; subst h; simp
