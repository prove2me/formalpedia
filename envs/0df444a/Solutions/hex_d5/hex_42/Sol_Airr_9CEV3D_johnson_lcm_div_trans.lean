-- Prove2me | solution 1 for Airr_9CEV3D.johnson_lcm_div_trans
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:54:03.350909+00:00
-- url     : https://prove2.me/submissions/d7a05b3e-ba06-4252-bbf2-54ef72b81b59

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D
import Theorems.hex_c1.hex_98.Thm_Airr_9CEV3D_johnson_trans_alt

open Airr_9CEV3D

theorem solution (n k : Nat) (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    k ∣ johnsonTrans n k ∧ (n - k) ∣ johnsonTrans n k := by
  constructor
  · rw [johnson_trans_alt n k hk hkn]
    exact Nat.dvd_mul_right k _
  · exact Nat.dvd_mul_right (n - k) _
