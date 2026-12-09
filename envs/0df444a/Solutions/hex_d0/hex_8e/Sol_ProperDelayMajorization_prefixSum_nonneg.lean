-- Prove2me | solution 1 for ProperDelayMajorization.prefixSum_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:16:52.995522+00:00
-- url     : https://prove2.me/submissions/3f03276d-9c7f-4b0f-a36e-6d03f6d352ad

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem solution (r : Nat) (xs : List Int) (h : AllNonneg xs) :
    0 ≤ prefixSum r xs := by
  induction r generalizing xs with
  | zero => simp [prefixSum]
  | succ r ih =>
    cases xs with
    | nil => simp [prefixSum]
    | cons a as =>
      simp only [prefixSum]
      have ha : 0 ≤ a := h a (List.mem_cons_self ..)
      have has : 0 ≤ prefixSum r as := ih as (fun y hy => h y (List.mem_cons_of_mem a hy))
      omega
