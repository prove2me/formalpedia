-- Prove2me | solution 2 for Airr_8QKBGF.SchurGramHouseholderPEnergy.thm2_householder_cauchy_schwarz_p2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:59:38.610615+00:00
-- url     : https://prove2.me/submissions/fb0f4c6f-06c1-4b87-9b77-edbc2e7007a1

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF
import Theorems.hex_0a.hex_65.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_int_sq_nonneg

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem solution (tau S2 D : Int) :
    4 * (D - tau) * (tau + S2) ≤ (D + S2) * (D + S2) := by
  have hsq : 0 ≤ (D - 2 * tau - S2) * (D - 2 * tau - S2) := int_sq_nonneg _
  have hid : (D + S2) * (D + S2) - 4 * (D - tau) * (tau + S2) =
      (D - 2 * tau - S2) * (D - 2 * tau - S2) := by
    simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]
    have c1 : 2 * tau * (2 * tau) = 4 * (tau * tau) := by
      have h4 : (2 : Int) * 2 = 4 := rfl; rw [← h4]; ac_rfl
    have c2 : D * S2 = S2 * D := Int.mul_comm _ _
    have c3 : D * (2 * tau) = 2 * (D * tau) := by ac_rfl
    have c4 : 2 * tau * D = 2 * (D * tau) := by ac_rfl
    have c5 : 2 * tau * S2 = 2 * (S2 * tau) := by ac_rfl
    have c6 : S2 * (2 * tau) = 2 * (S2 * tau) := by ac_rfl
    have c7 : 4 * D * tau = 4 * (D * tau) := Int.mul_assoc _ _ _
    have c8 : 4 * D * S2 = 4 * (S2 * D) := by ac_rfl
    have c9 : 4 * tau * tau = 4 * (tau * tau) := Int.mul_assoc _ _ _
    have c10 : 4 * tau * S2 = 4 * (S2 * tau) := by ac_rfl
    omega
  omega
