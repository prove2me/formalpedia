-- Prove2me | solution 1 for Airr_9TJVTH.ym222_universal_cauchy_schwarz
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T14:16:13.565762+00:00
-- url     : https://prove2.me/submissions/1d2106ff-d23e-4f0c-83d2-9037703d3e27

import Definitions.hex_62.hex_e6.Def_Core_9TJVTH
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Airr_9TJVTH

theorem pair_aux (a : Nat) : ∀ xs : List Nat, 2 * (a * sumList xs) ≤ xs.length * (a * a) + sumSq xs := by
  intro xs
  induction xs with
  | nil => simp [sumList, sumSq]
  | cons x xs ih =>
    simp only [sumList, sumSq, List.length_cons]
    have h2 : 2 * (a * x) ≤ a * a + x * x := by nlinarith [sq_nonneg ((a : Int) - x)]
    nlinarith

theorem solution (xs : List Nat) :
    sumList xs * sumList xs ≤ xs.length * sumSq xs := by
  induction xs with
  | nil => simp [sumList, sumSq]
  | cons x xs ih =>
    simp only [sumList, sumSq, List.length_cons]
    have h := pair_aux x xs
    nlinarith
