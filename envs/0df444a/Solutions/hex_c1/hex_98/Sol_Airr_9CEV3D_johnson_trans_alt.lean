-- Prove2me | solution 1 for Airr_9CEV3D.johnson_trans_alt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:53:46.642706+00:00
-- url     : https://prove2.me/submissions/3eea3fcd-7877-4013-bdc0-49d0117500e4

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D
import Theorems.hex_21.hex_aa.Thm_Airr_9CEV3D_binom_absorb
import Theorems.hex_07.hex_c2.Thm_Airr_9CEV3D_binom_symm

open Airr_9CEV3D

theorem solution (n k : Nat) (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    johnsonTrans n k = k * binom (n - 1) k := by
  unfold johnsonTrans
  have hn1 : 1 ≤ n - 1 := by omega
  have ha1 := binom_absorb (n - 1) k hk hkn
  have hsub : n - 1 - 1 = n - 2 := by omega
  rw [hsub] at ha1
  have ha2 := binom_absorb (n - 1) (n - k) (by omega) (by omega)
  rw [hsub] at ha2
  have hs1 := binom_symm (n - 1) (k - 1) (by omega)
  have hd1 : n - 1 - (k - 1) = n - k := by omega
  rw [hd1] at hs1
  have hs2 := binom_symm (n - 2) (k - 1) (by omega)
  have hd2 : n - 2 - (k - 1) = n - k - 1 := by omega
  rw [hd2] at hs2
  rw [hs1, ha2, ← hs2, ← ha1]
