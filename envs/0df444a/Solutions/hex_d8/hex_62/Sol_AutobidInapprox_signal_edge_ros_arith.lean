-- Prove2me | solution 1 for AutobidInapprox.signal_edge_ros_arith
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:24:04.46989+00:00
-- url     : https://prove2.me/submissions/f0e152c7-a5a4-4e11-b9ce-bf7d911db2ea

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

theorem solution (ε γ M x : ℝ) (hε : 0 ≤ ε) (hγ : γ ≤ 1) (hM : 1 + ε < M)
    (h : 1 + ε - γ * (1 + ε) + x * ((1 + ε) / M) - x = 0) : 1 - γ ≤ x := by
  have hMpos : 0 < M := by linarith
  set c := (1 + ε) / M with hc
  have hc0 : 0 < c := div_pos (by linarith) hMpos
  have hc1 : c < 1 := by rw [hc, div_lt_one hMpos]; exact hM
  -- x (1 - c) = (1 + ε)(1 - γ) ≥ (1 - γ) ≥ (1 - γ)(1 - c)
  have key : (x - (1 - γ)) * (1 - c) ≥ 0 := by
    nlinarith [mul_nonneg hε (show (0:ℝ) ≤ 1 - γ by linarith),
      mul_nonneg (show (0:ℝ) ≤ 1 - γ by linarith) hc0.le]
  by_contra hx
  push_neg at hx
  have : (x - (1 - γ)) * (1 - c) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (by linarith)
  linarith
