-- Prove2me | solution 1 for ProperDelayMajorization.prefixSum_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:16:13.384976+00:00
-- url     : https://prove2.me/submissions/d6c13a12-d433-482b-9feb-773df64a980b

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem solution (r : Nat) (x y : List Int) (hlen : x.length = y.length) :
    prefixSum r (addList x y) = prefixSum r x + prefixSum r y := by
  induction r generalizing x y with
  | zero => simp [prefixSum]
  | succ r ih =>
    cases x with
    | nil =>
      cases y with
      | nil => simp [addList, prefixSum]
      | cons _ _ => simp at hlen
    | cons a as =>
      cases y with
      | nil => simp at hlen
      | cons b bs =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [addList, prefixSum]
        rw [ih as bs hlen]
        omega
