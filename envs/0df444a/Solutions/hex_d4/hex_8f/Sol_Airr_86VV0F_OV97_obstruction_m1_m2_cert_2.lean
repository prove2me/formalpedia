-- Prove2me | solution 2 for Airr_86VV0F.OV97.obstruction_m1_m2_cert
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:43:08.554479+00:00
-- url     : https://prove2.me/submissions/d2c024c1-c910-4cd5-ba94-438b8b418c2f

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution :
    -((4 : Int) * (fact 4 : Int)) = -96 ∧
    -((8 : Int) * (fact 8 : Int)) = -322560 := by
  decide
