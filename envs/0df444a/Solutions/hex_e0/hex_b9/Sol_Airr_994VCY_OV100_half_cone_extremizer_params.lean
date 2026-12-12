-- Prove2me | solution 1 for Airr_994VCY.OV100.half_cone_extremizer_params
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:28:43.553314+00:00
-- url     : https://prove2.me/submissions/6050a5e0-0360-44b5-abea-3e0c673d436c

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem solution (a b m : Nat) :
    let n := 4 * a + 3 * b + m
    let r := 2 * a + 2 * b + m
    let nu := 2 * a + b
    n = r + nu ∧ 2 * a + b = nu := by
  refine ⟨?_, ?_⟩ <;> omega
