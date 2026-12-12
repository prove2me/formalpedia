-- Prove2me | solution 1 for Airr_994VCY.OV100.mul_const_m
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:24:57.063531+00:00
-- url     : https://prove2.me/submissions/c788c293-37e2-4641-b974-8dbeba8bdec0

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem solution (x k y : Int) : x * (k * y) = k * (x * y) := Int.mul_left_comm x k y
