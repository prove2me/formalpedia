-- Prove2me | solution 1 for TransitiveTournamentPGST.sTT_shift_interior
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:19:35.758705+00:00
-- url     : https://prove2.me/submissions/bee9aa74-e28e-4435-8de6-acec01a9c860

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST

theorem solution (i j : Nat) : sTT (i + 1) (j + 1) = sTT i j := by
  unfold sTT
  by_cases h1 : i < j
  · have h1' : i + 1 < j + 1 := Nat.succ_lt_succ h1
    simp [h1, h1']
  · have h1' : ¬ i + 1 < j + 1 := fun h => h1 (Nat.lt_of_succ_lt_succ h)
    by_cases h2 : j < i
    · have h2' : j + 1 < i + 1 := Nat.succ_lt_succ h2
      simp [h1, h1', h2, h2']
    · have h2' : ¬ j + 1 < i + 1 := fun h => h2 (Nat.lt_of_succ_lt_succ h)
      simp [h1, h1', h2, h2']
