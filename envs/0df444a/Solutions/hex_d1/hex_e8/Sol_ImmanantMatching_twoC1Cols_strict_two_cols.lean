-- Prove2me | solution 1 for ImmanantMatching.twoC1Cols_strict_two_cols
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:56:00.676378+00:00
-- url     : https://prove2.me/submissions/c37602e0-e64e-4bbc-a2d0-863b97a24278

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G
import Mathlib

open ImmanantMatching

theorem shift_aux (L : List Nat) : ∀ j : Nat, twoC1Cols j L = 2 * (j : Int) * (sumCols L : Int) + twoC1Cols 0 L := by
  induction L with
  | nil => intro j; simp [twoC1Cols, sumCols]
  | cons c r ih =>
    intro j
    have h1 := ih (j+1)
    have h2 := ih 1
    simp only [twoC1Cols, sumCols] at *
    push_cast at *
    nlinarith

theorem lb_aux (L : List Nat) : twoC1Cols 0 L ≥ -((sumCols L : Int) * ((sumCols L : Int) - 1)) := by
  induction L with
  | nil => simp [twoC1Cols, sumCols]
  | cons c r ih =>
    have h := shift_aux r 1
    simp only [twoC1Cols, sumCols]
    push_cast
    have : (0:Int) ≤ (c:Int) * (sumCols r : Int) := by positivity
    have h0 : (0:Int) ≤ (sumCols r : Int) := by positivity
    nlinarith

theorem solution (c : Nat) (rest : List Nat) (hS : sumCols rest ≥ 1) :
    twoC1Cols 0 (c :: rest) >
      -((sumCols (c :: rest) : Int) * ((sumCols (c :: rest) : Int) - 1)) := by
  have h := shift_aux rest 1
  push_cast at h
  have ih := lb_aux rest
  simp only [twoC1Cols, sumCols]
  push_cast
  have hS' : (1:Int) ≤ (sumCols rest : Int) := by exact_mod_cast hS
  have : (0:Int) ≤ (c:Int) * (sumCols rest : Int) := by positivity
  nlinarith
