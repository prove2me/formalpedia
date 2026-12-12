-- Prove2me | solution 1 for Airr_994VCY.OV100.c31_bloch_polynomial_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:27:18.827944+00:00
-- url     : https://prove2.me/submissions/f0babf6a-d8e6-4bfa-8d6f-766474bcf910

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem solution (D12 D14 trQ2 sQs : Int) (hD14 : D14 = D12 * D12) :
    12 * ((16 - D12) * (8 + D12)) -
    4 * (264 - 12 * D12 - (8 - 16 * D12 + 3 * D14 + 6 * trQ2 - 12 * sQs)) -
    2 * ((16 - D12) * (16 - D12)) =
    144 * D12 - 2 * D14 + 24 * trQ2 - 48 * sQs := by
  have h1 : (16 - D12) * (8 + D12) = 128 + 8 * D12 - D12 * D12 := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]; omega
  have h2 : (16 - D12) * (16 - D12) = 256 - 32 * D12 + D12 * D12 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  rw [h1, h2, ← hD14]
  omega
