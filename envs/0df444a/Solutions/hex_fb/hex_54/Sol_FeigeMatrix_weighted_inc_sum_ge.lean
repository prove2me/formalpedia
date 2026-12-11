-- Prove2me | solution 1 for FeigeMatrix.weighted_inc_sum_ge
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:27:21.999636+00:00
-- url     : https://prove2.me/submissions/f204a7f9-dc46-4aa2-9749-1d87fe939979

import Definitions.hex_d8.hex_b0.Def_FeigeMatrix_9B98XN

open FeigeMatrix

theorem solution (xs : List (Int × Int)) (c : Int)
    (hnonneg : ∀ p, p ∈ xs -> 0 <= p.1)
    (hcoeff : ∀ p, p ∈ xs -> c <= p.2) :
    incSum xs * c <= weightedIncSum xs := by
  induction xs with
  | nil => simp [incSum, weightedIncSum]
  | cons p xs ih =>
    have hp1 : 0 <= p.1 := hnonneg p (by simp)
    have hp2 : c <= p.2 := hcoeff p (by simp)
    have ih' := ih (fun q hq => hnonneg q (by simp [hq])) (fun q hq => hcoeff q (by simp [hq]))
    have hmul : p.1 * c <= p.1 * p.2 := Int.mul_le_mul_of_nonneg_left hp2 hp1
    simp only [incSum, weightedIncSum]
    rw [Int.add_mul]
    omega
