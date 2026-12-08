-- Prove2me | solution 1 for DominoTilingCore.geomSum_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T07:45:18.263427+00:00
-- url     : https://prove2.me/submissions/36d2a564-e82c-4611-9f74-ef64f308fafe

import Definitions.hex_84.hex_86.Def_DominoTilingCore_9H5B1H

open DominoTilingCore

theorem solution (z : Int) (b : Nat) :
    (z - 1) * geomSum z b = ipow z b - 1 := by
  induction b with
  | zero =>
    unfold geomSum ipow
    exact Int.mul_zero _
  | succ b ih =>
    unfold geomSum
    rw [Int.mul_add, ih]
    have hterm : (z - 1) * ipow z b = ipow z (b + 1) - ipow z b := by
      change (z - 1) * ipow z b = z * ipow z b - ipow z b
      rw [Int.sub_mul, Int.one_mul]
    rw [hterm]
    omega
