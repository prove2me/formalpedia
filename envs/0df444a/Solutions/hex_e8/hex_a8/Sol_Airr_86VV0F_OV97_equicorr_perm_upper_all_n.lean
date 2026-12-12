-- Prove2me | solution 1 for Airr_86VV0F.OV97.equicorr_perm_upper_all_n
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:47:32.533085+00:00
-- url     : https://prove2.me/submissions/e8eeedad-a0aa-4b18-8b22-1fc7f8d4b911

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F
import Theorems.hex_5f.hex_16.Thm_Airr_86VV0F_OV97_denU_pos
import Theorems.hex_e2.hex_5c.Thm_Airr_86VV0F_OV97_equicorr_all_n_upper_envelope
import Theorems.hex_75.hex_bd.Thm_Airr_86VV0F_OV97_int_pow_pos
import Theorems.hex_35.hex_b5.Thm_Airr_86VV0F_OV97_upper_endpoint_comparison

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution (n : Nat) (hn : 3 ≤ n) :
    8 * ((n : Int) - 1) * scaledI (n : Int) (n - 2) ≤ (4 * (n : Int) - 1) * (n : Int) ^ (n - 2) := by
  by_cases h10 : n ≤ 10
  · match n with
    | 3 => decide | 4 => decide | 5 => decide | 6 => decide
    | 7 => decide | 8 => decide | 9 => decide | 10 => decide
  · have henv := equicorr_all_n_upper_envelope (n : Int) (by omega) (n - 2) (by omega)
    have hm : ((n - 2 : Nat) : Int) = (n : Int) - 2 := by omega
    rw [hm] at henv
    have hden : 0 < denU (n : Int) ((n : Int) - 2) := denU_pos (n : Int) ((n : Int) - 2) (by omega) (by omega)
    have hpow : 0 < (n : Int) ^ (n - 2) := int_pow_pos (by omega) (n - 2)
    have hend := upper_endpoint_comparison (n : Int)
    have h1 := Int.mul_le_mul_of_nonneg_left henv (by omega : 0 ≤ 8 * ((n : Int) - 1))
    have h2 : 8 * ((n : Int) - 1) * numU (n : Int) ((n : Int) - 2) ≤
        (4 * (n : Int) - 1) * denU (n : Int) ((n : Int) - 2) := by omega
    have h3 := Int.mul_le_mul_of_nonneg_left h2 (by omega : 0 ≤ (n : Int) ^ (n - 2))
    have hl : 8 * ((n : Int) - 1) * (scaledI (n : Int) (n - 2) * denU (n : Int) ((n : Int) - 2)) =
        (8 * ((n : Int) - 1) * scaledI (n : Int) (n - 2)) * denU (n : Int) ((n : Int) - 2) := by ac_rfl
    have hmid : 8 * ((n : Int) - 1) * ((n : Int) ^ (n - 2) * numU (n : Int) ((n : Int) - 2)) =
        (n : Int) ^ (n - 2) * (8 * ((n : Int) - 1) * numU (n : Int) ((n : Int) - 2)) := by ac_rfl
    have hr : (n : Int) ^ (n - 2) * ((4 * (n : Int) - 1) * denU (n : Int) ((n : Int) - 2)) =
        ((4 * (n : Int) - 1) * (n : Int) ^ (n - 2)) * denU (n : Int) ((n : Int) - 2) := by ac_rfl
    rw [hl, hmid] at h1; rw [hr] at h3
    have hcomb := Int.le_trans h1 h3
    rcases Int.le_total (8 * ((n : Int) - 1) * scaledI (n : Int) (n - 2)) ((4 * (n : Int) - 1) * (n : Int) ^ (n - 2)) with hok | hbad
    · exact hok
    · have hgt : (4 * (n : Int) - 1) * (n : Int) ^ (n - 2) = 8 * ((n : Int) - 1) * scaledI (n : Int) (n - 2) ∨
                 (4 * (n : Int) - 1) * (n : Int) ^ (n - 2) < 8 * ((n : Int) - 1) * scaledI (n : Int) (n - 2) := by omega
      rcases hgt with heq | hlt
      · omega
      · have hpos := Int.mul_pos (by omega : 0 < 8 * ((n : Int) - 1) * scaledI (n : Int) (n - 2) - (4 * (n : Int) - 1) * (n : Int) ^ (n - 2)) hden
        rw [Int.sub_mul] at hpos; omega
