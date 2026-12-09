-- Prove2me | solution 1 for FrontierF133.chebT2_cassini
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:28:35.777219+00:00
-- url     : https://prove2.me/submissions/b5f4b925-adae-4bfd-9e11-b7ff2c74dc99

import Definitions.hex_cd.hex_55.Def_CrownMobiusSNFCore_8X88DZ
import Theorems.hex_78.hex_ba.Thm_FrontierF133_quad4_step

open FrontierF133

theorem solution (k : Nat) :
    chebT2 (k + 1) * chebT2 (k + 1) - 4 * chebT2 (k + 1) * chebT2 k + chebT2 k * chebT2 k = -3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hrec : chebT2 (k + 2) = 4 * chebT2 (k + 1) - chebT2 k := rfl
    rw [hrec, quad4_step (chebT2 k) (chebT2 (k + 1))]
    exact ih
