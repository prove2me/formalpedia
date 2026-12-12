-- Prove2me | solution 1 for Airr_994VCY.OV100.five_vec_sharp_endpoint_certificates
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:31:32.169573+00:00
-- url     : https://prove2.me/submissions/a32d727b-1ffd-43ce-a477-9418db49168b

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem solution :
    (3703 * 220 > 53 * 15360) ∧
    (11 * 220 > 53 * 45) ∧
    (1333 * 220 > 53 * 5445) ∧
    (98 * 4 < 7 * 57) ∧
    ((5 * (285 + 3) - (935 + 1)) * 4 = 7 * (285 + 3)) := by
  decide
