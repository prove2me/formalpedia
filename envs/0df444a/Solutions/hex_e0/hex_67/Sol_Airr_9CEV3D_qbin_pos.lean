-- Prove2me | solution 1 for Airr_9CEV3D.qbin_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:52:31.000076+00:00
-- url     : https://prove2.me/submissions/a6c56ca6-f9a6-4b71-8a77-1ea3ac7f6b17

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D

open Airr_9CEV3D

theorem solution (q n k : Nat) (hkn : k ≤ n) : 1 ≤ qbin q n k := by
  induction n generalizing k with
  | zero => cases k with
    | zero => simp [qbin]
    | succ k => omega
  | succ n ih => cases k with
    | zero => simp [qbin]
    | succ k =>
      have := ih k (by omega)
      show 1 ≤ qbin q n k + powNat q (k+1) * qbin q n (k+1)
      omega
