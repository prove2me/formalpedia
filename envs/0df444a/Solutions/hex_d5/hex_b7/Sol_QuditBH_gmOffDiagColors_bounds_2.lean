-- Prove2me | solution 2 for QuditBH.gmOffDiagColors_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:02:23.065635+00:00
-- url     : https://prove2.me/submissions/cd8622e6-e7eb-4b76-acef-aae40ce7255a

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem solution (K : Nat) (hK : 2 <= K) :
    2 <= gmOffDiagColors K ∧ gmOffDiagColors K <= 2 * K := by
  unfold gmOffDiagColors
  split <;> omega
