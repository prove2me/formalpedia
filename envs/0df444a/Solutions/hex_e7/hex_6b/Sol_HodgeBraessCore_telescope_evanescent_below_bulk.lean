-- Prove2me | solution 1 for HodgeBraessCore.telescope_evanescent_below_bulk
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:57:37.120638+00:00
-- url     : https://prove2.me/submissions/bb36c281-02cf-4816-bf77-637d8ef78342

import Definitions.hex_3e.hex_58.Def_HodgeBraessCore_8YFBTZ

open HodgeBraessCore

theorem solution (q : Int) (hq : 2 ≤ q) :
    0 < q * q - 2 ∧
    0 < q * q - 1 ∧
    q * q - 2 < (q - 1) * (q - 1) * (q * q - 1) := by
  have hq2 : 4 ≤ q * q := by
    have : 2 * 2 ≤ q * q := Int.mul_le_mul hq hq (by omega) (by omega)
    omega
  refine ⟨by omega, by omega, ?_⟩
  have hqm1 : 1 ≤ q - 1 := by omega
  have hsq : 1 ≤ (q - 1) * (q - 1) := by
    have : 1 * 1 ≤ (q - 1) * (q - 1) := Int.mul_le_mul hqm1 hqm1 (by omega) (by omega)
    omega
  have hmul : 1 * (q * q - 1) ≤ (q - 1) * (q - 1) * (q * q - 1) :=
    Int.mul_le_mul_of_nonneg_right hsq (by omega)
  omega
