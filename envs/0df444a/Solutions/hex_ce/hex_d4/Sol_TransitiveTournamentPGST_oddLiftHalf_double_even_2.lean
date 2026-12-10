-- Prove2me | solution 2 for TransitiveTournamentPGST.oddLiftHalf_double_even
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T03:22:19.456835+00:00
-- url     : https://prove2.me/submissions/10832079-f0c2-4155-81f0-dd975183211a

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST
theorem solution (n d : Nat) (hd : d % 2 = 0) :
    2 * oddLiftHalf n d = d := by
  unfold oddLiftHalf
  rw [if_pos hd]
  omega
