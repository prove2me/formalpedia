-- Prove2me | solution 2 for AvramDividend.Classical.chat08_levy_increment_cocycle_partition
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:12:30.595188+00:00
-- url     : https://prove2.me/submissions/784e5458-7124-4de0-888e-4fbc2ab3af3f

import Mathlib.Tactic.Ring
import Mathlib.Probability.Process.Stopping

open scoped NNReal
theorem solution
    {Ω : Type*} (Y : ℝ≥0 → Ω → ℝ)
    (t u v : ℝ≥0) (ω : Ω) :
    Y (t + u + v) ω - Y t ω =
      (Y (t + u + v) ω - Y (t + u) ω) +
      (Y (t + u) ω - Y t ω) := by
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | simp
  | simp_all
  | omega
  | linarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
