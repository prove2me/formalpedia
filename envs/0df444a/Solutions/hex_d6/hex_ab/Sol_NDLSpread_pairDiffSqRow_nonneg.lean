-- Prove2me | solution 1 for NDLSpread.pairDiffSqRow_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:18:15.034757+00:00
-- url     : https://prove2.me/submissions/bb54b733-8905-461f-a642-7a3b8adf128c

import Definitions.hex_93.hex_38.Def_NDLSpreadAndKyFanCore_931ARP
import Theorems.hex_4b.hex_80.Thm_NDLSpread_sq_nonneg_int

open NDLSpread

theorem solution (a : Int) (ys : List Int) : 0 ≤ pairDiffSqRow a ys := by
  induction ys with
  | nil => exact Int.le_refl 0
  | cons y ys ih =>
    dsimp [pairDiffSqRow]
    exact Int.add_nonneg (sq_nonneg_int (a - y)) ih
