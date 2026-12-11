-- Prove2me | solution 1 for Airr_9CEV3D.grassmann_k2_q2_trans_mod4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:57:42.509796+00:00
-- url     : https://prove2.me/submissions/74262393-6620-40e2-bc31-7c9a77332029

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D
import Theorems.hex_34.hex_1b.Thm_Airr_9CEV3D_qnum_succ_eq

open Airr_9CEV3D

theorem solution (n : Nat) (hn : 4 ≤ n) :
    (6 * qnum 2 (n - 2) + 32 * qbin 2 (n - 2) 2) % 4 = 2 := by
  have hsub : n - 2 = (n - 3) + 1 := by omega
  rw [hsub, qnum_succ_eq]
  have hnm : 6 * (2 * qnum 2 (n - 3) + 1) + 32 * qbin 2 ((n - 3) + 1) 2 =
      4 * (3 * qnum 2 (n - 3) + 1 + 8 * qbin 2 ((n - 3) + 1) 2) + 2 := by
    omega
  rw [hnm, Nat.add_comm, Nat.mul_comm 4, Nat.add_mul_mod_self_right]
