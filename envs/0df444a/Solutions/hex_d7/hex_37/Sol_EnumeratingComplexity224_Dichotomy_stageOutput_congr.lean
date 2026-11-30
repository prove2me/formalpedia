-- Prove2me | solution 1 for EnumeratingComplexity224.Dichotomy.stageOutput_congr
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:57:15.508141+00:00
-- url     : https://prove2.me/submissions/4bfcd5a4-b1ef-447a-bab8-68d69998e0d3

import Definitions.hex_d1.hex_1a.Def_EnumeratingComplexity224_Dichotomy_Machines

open EnumeratingComplexity224.Dichotomy

namespace EC224D1

theorem step_head (m : Machine) (p y : Word) (w : Tape) (s : Configuration) :
    (machineStep m p y w s).head ≤ s.head + 1 := by
  unfold machineStep
  split
  · simp
  · dsimp only
    split <;> simp

theorem run_head (m : Machine) (p y : Word) (w : Tape) (t : ℕ) :
    (machineRun m p y w t).head ≤ t := by
  induction t with
  | zero => simp [machineRun]; rfl
  | succ t ih =>
    have := step_head m p y w (machineRun m p y w t)
    simp only [machineRun]; omega

theorem step_congr (m : Machine) (p y : Word) (v w : Tape) (s : Configuration)
    (h : v s.head = w s.head) : machineStep m p y v s = machineStep m p y w s := by
  unfold machineStep
  simp only [h]

theorem run_congr (m : Machine) (p y : Word) (v w : Tape) (T : ℕ)
    (h : ∀ i < T, v i = w i) : ∀ t ≤ T, machineRun m p y v t = machineRun m p y w t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    simp only [machineRun]
    rw [ih (by omega)]
    apply step_congr
    apply h
    have := run_head m p y w t
    omega

end EC224D1

theorem solution (m : Machine) (p y : Word) (v w : Tape) (t : ℕ)
    (h : ∀ i < t, v i = w i) :
    stageOutput m p y v t = stageOutput m p y w t := by
  unfold stageOutput
  rw [EC224D1.run_congr m p y v w t h t le_rfl]
