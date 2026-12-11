-- Prove2me | solution 2 for HeisenbergDavenport.hpow_p_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:05:32.92322+00:00
-- url     : https://prove2.me/submissions/db1a34c4-62e8-4f26-a587-f250d8a8a2f0

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9
import Theorems.hex_ae.hex_45.Thm_HeisenbergDavenport_hpow_formula

open HeisenbergDavenport

theorem solution (k : Nat) (g : HElem) :
    HEqMod k (hpow k g (2 * k + 1)) hone := by
  rw [hpow_formula]
  unfold HEqMod hmod hone pInt
  have hnat : ((2 * k + 1 : Nat) : Int) = 2 * (k : Int) + 1 := by omega
  simp only [hnat, Int.mul_emod_right, Int.zero_emod]
