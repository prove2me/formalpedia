-- Prove2me | solution 1 for Auto.aux_nonlastIndex_lt
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T10:29:27.988608+00:00
-- url     : https://prove2.me/submissions/766768e7-5352-4b72-a72b-6408f44cd781

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity


set_option autoImplicit false

theorem solution (n : ℕ) (i : Fin (n + 1)) (hi : i ≠ Fin.last n) :
    i.1 < n := by
  by_contra h
  have hge : n ≤ i.1 := Nat.le_of_not_gt h
  have hle : i.1 ≤ n := Nat.le_of_lt_succ i.2
  apply hi
  apply Fin.ext
  simp only [Fin.val_last]
  omega
