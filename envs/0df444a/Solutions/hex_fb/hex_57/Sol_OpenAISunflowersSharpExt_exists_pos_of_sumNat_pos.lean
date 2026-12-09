-- Prove2me | solution 1 for OpenAISunflowersSharpExt.exists_pos_of_sumNat_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:07:39.411949+00:00
-- url     : https://prove2.me/submissions/68f460b7-77d0-4085-b6ad-db181685b246

import Definitions.hex_7e.hex_f3.Def_OpenAISunflowersSharpExt_92PT7F

open OpenAISunflowersSharpExt

theorem solution (xs : List Nat) (h : 0 < sumNat xs) :
    ∃ x ∈ xs, 0 < x := by
  induction xs with
  | nil => cases h
  | cons a as ih =>
    change 0 < a + sumNat as at h
    by_cases ha : 0 < a
    · exact ⟨a, List.Mem.head as, ha⟩
    · have htail : 0 < sumNat as := by omega
      rcases ih htail with ⟨x, hmem, hx⟩
      exact ⟨x, List.Mem.tail a hmem, hx⟩
