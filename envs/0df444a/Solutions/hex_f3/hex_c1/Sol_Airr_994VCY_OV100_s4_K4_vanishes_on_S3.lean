-- Prove2me | solution 1 for Airr_994VCY.OV100.s4_K4_vanishes_on_S3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:25:19.995033+00:00
-- url     : https://prove2.me/submissions/fbd05cc3-e517-413d-9f49-2eb9626359b9

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem solution :
    (perms4.filter (fun p => p.getD 3 0 == 3)).map (fun p => chi22 p - chi211 p + chi1111 p) =
    [0, 0, 0, 0, 0, 0] := by
  decide
