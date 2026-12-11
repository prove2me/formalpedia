-- Prove2me | solution 1 for CommutatorEuler.disc_d4_orthogonal_floor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:16:56.430417+00:00
-- url     : https://prove2.me/submissions/eabf9779-b1d0-46f8-a4f0-158a32cd1aea

import Definitions.hex_a6.hex_4b.Def_CommutatorEuler_824AEH

open CommutatorEuler

theorem solution (u v D E : Int)
    (hD : 0 ≤ D) (huM : u ≤ 4 * D) (hv0 : 0 ≤ v) (hvM : v ≤ 4 * E) :
    32 * (D * E) ≤ 320 * (D * E) - 18 * (u * v) := by
  have ha : u * v ≤ (4 * D) * v := Int.mul_le_mul_of_nonneg_right huM hv0
  have hb : (4 * D) * v ≤ (4 * D) * (4 * E) := Int.mul_le_mul_of_nonneg_left hvM (by omega)
  have h1 : u * v ≤ (4 * D) * (4 * E) := Int.le_trans ha hb
  have h2 : (4 * D) * (4 * E) = 16 * (D * E) := by ac_rfl
  omega
