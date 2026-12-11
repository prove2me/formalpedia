-- Prove2me | solution 2 for Airr_9CEV3D.qbin_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:56:57.469767+00:00
-- url     : https://prove2.me/submissions/1d729916-9253-4e63-9402-6cbe121dce2d

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D

open Airr_9CEV3D

theorem solution (q n k : Nat) (hkn : k ≤ n) : 1 ≤ qbin q n k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; exact Nat.le_refl 1
  | succ n ih =>
    cases k with
    | zero => exact Nat.le_refl 1
    | succ k' =>
      simp only [qbin]
      have h1 := ih k' (by omega)
      omega
