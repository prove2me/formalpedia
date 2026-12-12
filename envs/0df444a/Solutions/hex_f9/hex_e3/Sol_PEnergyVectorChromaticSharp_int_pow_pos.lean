-- Prove2me | solution 1 for PEnergyVectorChromaticSharp.int_pow_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:23:31.84671+00:00
-- url     : https://prove2.me/submissions/dd371b65-13d3-4bc8-ae30-61652eb24b95

import Definitions.hex_36.hex_f6.Def_PEnergyVectorChromaticSharp_908RN5
import Theorems.hex_dc.hex_2d.Thm_PEnergyVectorChromaticSharp_int_pow_le_pow
import Theorems.hex_79.hex_dd.Thm_PEnergyVectorChromaticSharp_one_pow_eq

open PEnergyVectorChromaticSharp

theorem solution {x : Int} (hx : 1 ≤ x) (n : Nat) : 0 < x ^ n := by
  have hle := int_pow_le_pow (by omega : (0 : Int) ≤ 1) hx n
  rw [one_pow_eq n] at hle
  omega
