-- Prove2me | solution 1 for TransitiveTournamentPGST.oddLiftHalf_double_even
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:22:17.568886+00:00
-- url     : https://prove2.me/submissions/75d1fa74-97ec-4dd5-ae9b-e8a0add22f00

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST

theorem solution (n d : Nat) (hd : d % 2 = 0) :
    2 * oddLiftHalf n d = d := by
  unfold oddLiftHalf
  simp [hd]
  omega
