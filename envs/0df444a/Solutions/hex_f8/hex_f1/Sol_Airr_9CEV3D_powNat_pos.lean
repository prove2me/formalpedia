-- Prove2me | solution 1 for Airr_9CEV3D.powNat_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:52:19.853158+00:00
-- url     : https://prove2.me/submissions/b5095b10-6d7a-4667-b3f8-0ef6c6f166d9

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D

open Airr_9CEV3D

theorem solution (q m : Nat) (hq : 1 ≤ q) : 1 ≤ powNat q m := by
  induction m with
  | zero => simp [powNat]
  | succ m ih => simp only [powNat]; exact Nat.mul_pos hq ih
