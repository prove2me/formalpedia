-- Prove2me | solution 2 for Airr_9CEV3D.powNat_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:56:34.312637+00:00
-- url     : https://prove2.me/submissions/00c35862-a330-4f93-8c01-0db471593867

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D

open Airr_9CEV3D

theorem solution (q m : Nat) (hq : 1 ≤ q) : 1 ≤ powNat q m := by
  induction m with
  | zero => exact Nat.le_refl 1
  | succ m ih =>
    unfold powNat
    exact Nat.le_trans ih (Nat.le_mul_of_pos_left (powNat q m) (by omega))
