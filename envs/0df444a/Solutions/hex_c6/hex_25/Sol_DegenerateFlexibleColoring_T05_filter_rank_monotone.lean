-- Prove2me | solution 1 for DegenerateFlexibleColoring.T05_filter_rank_monotone
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:47:20.266733+00:00
-- url     : https://prove2.me/submissions/205f6b75-41d1-452a-acec-2f1faf0cb786

import Definitions.hex_27.hex_d0.Def_DegenerateFlexibleColoringCert_90NT7R

open DegenerateFlexibleColoring

theorem solution (rk : Nat → Nat) (c : Nat) (P : Nat → Bool) (U : List Nat) :
    countBefore rk c (U.filter P) ≤ countBefore rk c U := by
  induction U with
  | nil => simp [countBefore]
  | cons x xs ih =>
    simp only [List.filter]
    cases hP : P x with
    | false =>
      simp only [countBefore]
      omega
    | true =>
      simp only [countBefore]
      omega
