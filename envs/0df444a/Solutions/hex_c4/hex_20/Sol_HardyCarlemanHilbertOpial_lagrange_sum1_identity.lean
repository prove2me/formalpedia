-- Prove2me | solution 1 for HardyCarlemanHilbertOpial.lagrange_sum1_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T11:00:02.203413+00:00
-- url     : https://prove2.me/submissions/5a9b648a-947b-47e9-90bd-6d129edbce45

import Mathlib
import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial
theorem solution (g : Nat → Int) :
    ∀ N : Nat,
      (N : Int) * sum1 (fun k => g k ^ 2) N - (sum1 g N) ^ 2
        = sumPairs (fun i j => (g i - g j) ^ 2) N := by
  have aux : ∀ (h : Nat → Nat → Int) (n : Nat) (c : Int), sum1 (fun i => h i n + c) 0 = 0 := by
    intro h n c; simp [sum1]
  intro N
  induction N with
  | zero => simp [sum1, sumPairs]
  | succ n ih =>
    simp only [sumPairs, sum1]
    have e1 : ∀ m : Nat, sum1 (fun i => (g i - g (n+1))^2) m
        = sum1 (fun i => g i ^ 2) m - 2 * g (n+1) * sum1 g m + (m:Int) * g (n+1)^2 := by
      intro m
      induction m with
      | zero => simp [sum1]
      | succ m ihm => simp only [sum1]; rw [ihm]; push_cast; ring
    have e2 := e1 n
    have e3 : sum1 (fun k => g k ^ 2) n = sum1 (fun i => g i ^ 2) n := rfl
    rw [e2]
    have ih' : sumPairs (fun i j => (g i - g j) ^ 2) n = (n:Int) * sum1 (fun k => g k ^ 2) n - (sum1 g n) ^ 2 := ih.symm
    rw [ih']
    push_cast
    ring
