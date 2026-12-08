-- Prove2me | solution 1 for DominoTilingCore.domino_parity_balanced
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T07:44:11.33696+00:00
-- url     : https://prove2.me/submissions/d56891b6-b459-47d1-8b54-83cace467639

import Definitions.hex_84.hex_86.Def_DominoTilingCore_9H5B1H

open DominoTilingCore

theorem solution (x y : Int) :
    cellParity x y + cellParity (x + 1) y = 1 ∧
    cellParity x y + cellParity x (y + 1) = 1 := by
  unfold cellParity
  have h1 : (x + 1) + y = (x + y) + 1 := by omega
  have h2 : x + (y + 1) = (x + y) + 1 := by omega
  rw [h1, h2]
  constructor <;> omega
