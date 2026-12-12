-- Prove2me | solution 1 for Airr_994VCY.OV100.mul_const_r
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:24:40.455471+00:00
-- url     : https://prove2.me/submissions/88bfc122-8aeb-4287-815c-201fd7b59e80

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem solution (x k : Int) : x * k = k * x := Int.mul_comm x k
