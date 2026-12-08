-- Prove2me | solution 1 for DominoTilingCore.tiling_card_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T07:44:28.014604+00:00
-- url     : https://prove2.me/submissions/15df9cce-c5a2-457e-a46e-0c28e626e9d9

import Definitions.hex_84.hex_86.Def_DominoTilingCore_9H5B1H

open DominoTilingCore

theorem solution (m d : Nat) : sumConst m d = m * d := by
  induction m with
  | zero => simp [sumConst]
  | succ m ih =>
    unfold sumConst
    rw [ih, Nat.succ_mul]
