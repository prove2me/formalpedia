-- Prove2me | solution 1 for QuditBH.gmOffDiagColors_bounds
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T14:58:23.906903+00:00
-- url     : https://prove2.me/submissions/06ee43de-ff6b-4f61-b4c3-332dfb98f859

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH
theorem solution (K : Nat) (hK : 2 <= K) :
    2 <= gmOffDiagColors K ∧ gmOffDiagColors K <= 2 * K := by
  unfold gmOffDiagColors
  split <;> omega
